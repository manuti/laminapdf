// SPDX-FileCopyrightText: 2026 SECURE CODE METADYNAMICS SL
// SPDX-License-Identifier: MIT
// Content stream interpreter producing a display list (see interpreter.h).
#include <algorithm>
#include <array>
#include <cfloat>
#include <chrono>
#include <cmath>
#include <condition_variable>
#include <deque>
#include <map>
#include <mutex>
#include <string>
#include <thread>
#include <unordered_map>

#include "content/interpreter.h"
#include "text/text.h"
#include "displaylist/display_list.h"
#include "function/function.h"
#include "color/cmyk.h"
#include "color/color.h"
#include "font/font.h"
#include "image/image.h"
#include "syntax/filters.h"
#include "syntax/inflate_pipe.h"
#include "syntax/lexer.h"

#if defined(_MSC_VER)
#define LAMINA_NOINLINE __declspec(noinline)
#define LAMINA_ALWAYS_INLINE __forceinline
#else
#define LAMINA_NOINLINE __attribute__((noinline))
#define LAMINA_ALWAYS_INLINE inline __attribute__((always_inline))
#endif

namespace lamina {

bool g_lexOnly = false;

// The streams of a page's contents, decoded one at a time. Buffers stay alive while operands read from them
// are still pending (the next stream may hold their operator); otherwise the last one is reused.
// A large Flate stream is not decoded whole: a helper thread inflates it in pieces while the interpreter reads
// it through a window (partial() / refill()), so neither its decoded size nor its decoding time add up.
class ContentChain {
public:
    static constexpr size_t kPiece = InflatePipe::kPiece;  // window step
    static constexpr size_t kMargin = size_t(1) << 18;    // bytes ahead of the reader before the window moves on
    // Compressed size from which a stream is piped. Decoding whole (libdeflate) is about twice as fast as
    // inflating in pieces (zlib); piping pays off when the whole decoded stream would cost more. On Apple systems
    // that is early: the heap keeps freed large blocks, so each decoded stream of a few MB stays charged to the
    // process. Elsewhere freed blocks go back to the system, and only very large streams are worth it.
#ifdef __APPLE__
    static constexpr size_t kPipeMin = size_t(1) << 20;
#else
    static constexpr size_t kPipeMin = size_t(8) << 20;
#endif
    // From this compressed size on, a contents stream may inflate on several workers (on devices with
    // at least four cores). The pipe reads pieces ahead of the interpreter while those workers run.
    static constexpr size_t kContentsParMin = size_t(4) << 20;
    // Android: the reader's tile workers already use up to three cores; the parallel inflater takes at
    // most cores - 1 and 3 workers (nice'd tile workers keep getting time). Elsewhere flateParallel picks.
    static bool wantParallel(const Stream* s, int& threads) {
        threads = 0;
        const unsigned cores = std::thread::hardware_concurrency();
        if (s->len < kContentsParMin || cores < 4) return false;
#if defined(__ANDROID__)
        threads = int(std::min(cores - 1, 3u));
#else
        (void)cores;
#endif
        return true;
    }

    template <class V>
    ContentChain(Document& doc, const V* arr, const Stream* single,
                 void (*progress)(void*, int64_t, int64_t) = nullptr, void* progressUser = nullptr)
        : doc_(doc), single_(single), progress_(progress), progressUser_(progressUser) {
        if (arr)
            for (const Obj& o : *arr) items_.push_back(&o);
        join_ = items_.size() > 1;
    }
    ~ContentChain() { stopPipe(); }

    LAMINA_NOINLINE bool next(const uint8_t*& p, size_t& n, bool pending) {
        stopPipe();
        if (!pending && !keep_.empty()) {
            spare_.swap(keep_.back());
            keep_.clear();
        }
        for (;;) {
            const Stream* s = nullptr;
            if (single_) {
                s = single_;
                single_ = nullptr;
            } else if (i_ < items_.size()) {
                Obj so = doc_.resolve(*items_[i_++]);
                if (so.t != ObjType::Strm) {
                    missing = true;
                    continue;
                }
                s = so.s;
            } else {
                return false;
            }
            auto t0 = std::chrono::steady_clock::now();
            std::vector<uint8_t> b;
            b.swap(spare_);
            b.clear();
            const int64_t streamTotal = int64_t(s->len);
            if (progress_) progress_(progressUser_, 0, streamTotal);
            int parThreads = 0;
            const bool par = wantParallel(s, parThreads);
            if (s->len >= (par ? kContentsParMin : kPipeMin) &&
                (pipe_ = InflatePipe::open(doc_, s, par, parThreads))) {
                pipeEnd_ = false;
                fill(b, kPiece);
                reportProgress();
            } else {
                bool dmg = false;
                doc_.decode(s, b, true, &dmg);
                damaged |= dmg;
                b.push_back('\n');  // streams are separated as if by white space
                bytes += b.size();
                if (progress_) progress_(progressUser_, streamTotal, streamTotal);
            }
            ms += std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            keep_.push_back(std::move(b));
            p = keep_.back().data();
            n = keep_.back().size();
            return true;
        }
    }
    // More of the contents are still to come: of the current stream, or the streams after it. The streams of a
    // page are read as one, separated by white space: a token may go on from one into the next.
    bool partial() const { return (pipe_ != nullptr && !pipeEnd_) || (join_ && i_ < items_.size()); }
    // Moves the unread part of the window, from 'from' (<= p) on, to a new window holding at least 'want' bytes
    // past p (fewer at the end of the stream); returns from, p and end rebased onto it. (Pointers go in and out
    // by value: the lexer's position must not have its address taken, or it is kept in memory.)
    struct Window { const uint8_t *from, *p, *end; };
    LAMINA_NOINLINE Window refill(const uint8_t* from, const uint8_t* p, const uint8_t* end, size_t want,
                                  bool pending) {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<uint8_t> b;
        b.swap(spare_);
        b.assign(from, end);
        const size_t at = size_t(p - from);
        fill(b, at + want);
        reportProgress();
        if (!pending) {  // nothing points into the old windows any more
            spare_.swap(keep_.back());
            keep_.clear();
        }
        keep_.push_back(std::move(b));
        ms += std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
        const uint8_t* nf = keep_.back().data();
        return {nf, nf + at, nf + keep_.back().size()};
    }
    double ms = 0;
    uint64_t bytes = 0;
    bool missing = false;  // a stream of the contents array is missing
    bool damaged = false;  // a stream's data is damaged

private:
    void reportProgress() {
        if (!progress_ || !pipe_) return;
        const size_t total = pipe_->total();
        size_t done = std::min(pipe_->consumed(), total);
        if (pipeEnd_) done = total;  // the stream ended: whatever it left unread is trailing bytes
        progress_(progressUser_, int64_t(done), int64_t(total));
    }
    // Appends pieces to b until it holds 'want' bytes or the contents end (each stream followed by the
    // separating space).
    void fill(std::vector<uint8_t>& b, size_t want) {
        while (b.size() < want && partial()) {
            if (!pipe_ || pipeEnd_) {  // the next stream
                stopPipe();
                Obj so = doc_.resolve(*items_[i_++]);
                if (so.t != ObjType::Strm) {
                    missing = true;
                    continue;
                }
                const int64_t streamTotal = int64_t(so.s->len);
                if (progress_) progress_(progressUser_, 0, streamTotal);
                int parThreads = 0;
                const bool par = wantParallel(so.s, parThreads);
                if (so.s->len >= (par ? kContentsParMin : kPipeMin) &&
                    (pipe_ = InflatePipe::open(doc_, so.s, par, parThreads)))
                    continue;
                const size_t at = b.size();
                bool dmg = false;
                doc_.decode(so.s, scratch_, true, &dmg);
                damaged |= dmg;
                if (scratch_.size() > b.size()) {  // the larger buffer goes on; the smaller one is kept for reuse
                    scratch_.insert(scratch_.begin(), b.begin(), b.end());
                    b.swap(scratch_);
                } else {
                    b.insert(b.end(), scratch_.begin(), scratch_.end());
                }
                b.push_back('\n');
                bytes += b.size() - at;
                if (progress_) progress_(progressUser_, streamTotal, streamTotal);
                continue;
            }
            const size_t at = b.size();
            b.resize(want);
            const size_t got = pipe_->read(b.data() + at, want - at);
            b.resize(at + got);
            bytes += got;
            if (got < want - at) {  // end of the stream
                pipeEnd_ = true;
                b.push_back('\n');
                bytes += 1;
                reportProgress();  // the stream ended: report it complete before the next one starts
            }
        }
    }
    void stopPipe() {
        pipe_.reset();
        pipeEnd_ = false;
    }

    Document& doc_;
    const Stream* single_;
    void (*progress_)(void*, int64_t, int64_t) = nullptr;
    void* progressUser_ = nullptr;
    std::vector<const Obj*> items_;
    size_t i_ = 0;
    std::vector<std::vector<uint8_t>> keep_;
    std::vector<uint8_t> spare_, scratch_;
    std::unique_ptr<InflatePipe> pipe_;
    bool join_ = false;  // several streams
    bool pipeEnd_ = false;
};

std::string droppedNames(uint32_t dropped) {
    static const char* const kNames[] = {"mesh-size",  "shading-count", "dash-count",   "form-depth",
                                         "mask-depth", "pattern-depth", "group-depth"};
    std::string out;
    for (size_t i = 0; i < sizeof kNames / sizeof kNames[0]; ++i)
        if (dropped & (1u << i)) {
            if (!out.empty()) out += ',';
            out += kNames[i];
        }
    return out;
}

uint64_t PageDL::expandedSegments(size_t dl, int depth) const {
    if (depth > 32 || dl >= dls.size()) return 0;
    uint64_t n = 0;
    const DL& d = dls[dl];
    for (const Cmd& c : d.cmds) {
        if (c.op == Op::Path) {
            thread_local PathScratch ps;
            PathData pd = pathData(d, c, ps);
            for (uint32_t i = 0; i < c.b; ++i) {
                Verb v = Verb(pd.verbs[i]);
                n += (v == Verb::Line || v == Verb::Cubic);
            }
        } else if (c.op == Op::Instance) {
            n += expandedSegments(c.b, depth + 1);
        }
    }
    return n;
}

namespace {

constexpr uint32_t K(const char* s) {
    uint32_t k = 0;
    for (int i = 0; i < 3 && s[i]; ++i) k |= uint32_t(uint8_t(s[i])) << (8 * i);
    return k;
}

inline uint32_t packRGBA(double r, double g, double b, double a) {
    auto c = [](double v) { return uint32_t(std::clamp(v, 0.0, 1.0) * 255.0 + 0.5); };
    return c(r) | c(g) << 8 | c(b) << 16 | c(a) << 24;
}

struct FontInfo {
    bool cid = false;
    FontProgram* prog = nullptr;
    uint16_t pageIdx = 0;
    int textFont = -1;  // index in the TextSink
    // Per-page code -> slot cache (no locking, no FreeType on the hot path).
    int32_t slot8[256];
    mutable float adv8[256];
    std::unordered_map<uint32_t, uint16_t> slotCid;
    FontInfo() {
        std::fill(std::begin(slot8), std::end(slot8), -1);
        std::fill(std::begin(adv8), std::end(adv8), -1.f);
    }
    uint16_t slot(uint32_t code, float w) {
        if (!cid && code < 256) {
            if (slot8[code] < 0) slot8[code] = prog->slotFor(code, w);
            return uint16_t(slot8[code]);
        }
        auto it = slotCid.find(code);
        if (it != slotCid.end()) return it->second;
        uint16_t sl = prog->slotFor(code, w);
        slotCid.emplace(code, sl);
        return sl;
    }
    int firstChar = 0;
    std::vector<float> widths;
    float dw = 1000;
    float missing = 0;
    float scale = 1;  // Type3 FontMatrix factor
    std::unordered_map<uint32_t, float> cidW;
    // Vertical writing (9.7.4.3): DW2 and W2 give each CID's vertical advance w1 and position vector (vx, vy).
    bool vertical = false;
    float dw2vy = 880, dw2w1 = -1000;
    struct VMetrics { float w1, vx, vy; };
    std::unordered_map<uint32_t, VMetrics> cidW2;
    VMetrics vmetrics(uint32_t c, float w0) const {
        auto it = cidW2.find(c);
        return it != cidW2.end() ? it->second : VMetrics{dw2w1, w0 * 0.5f, dw2vy};
    }
    float width(uint32_t code) const {
        if (cid) {
            auto it = cidW.find(code);
            return it == cidW.end() ? dw : it->second;
        }
        int i = int(code) - firstChar;
        if (i >= 0 && i < int(widths.size())) return widths[size_t(i)] * scale;
        if (widths.empty() && prog && code < 256) {  // no Widths (standard fonts): the font program's own
            if (adv8[code] < 0) adv8[code] = prog->advance(code);
            if (adv8[code] > 0) return adv8[code];
        }
        return widths.empty() ? 500 : missing * scale;
    }
};


struct GState {
    Mat ctm;
    Paint paint;
    float lineWidthUser = 1;
    std::vector<float> dashUser;  // user-space dash array (normalized: even count, sum > 0) and phase
    float dashPhaseUser = 0;
    CSInfo* fillCS = nullptr;
    CSInfo* strokeCS = nullptr;
    double fillAlpha = 1, strokeAlpha = 1;
    uint16_t ocgBase = 0;  // optional content inherited by an inlined form (marked content does not follow q/Q)
    bool fillPattern = false, strokePattern = false;
    int clipDepth = 0;
    int clipLevel = 0;   // clipDepth at the last q (or the start of the content)
    int smaskDepth = 0;  // clipDepth at which the active soft-mask clip was pushed (0: none)
    float tc = 0, tw = 0, th = 1, tl = 0, ts = 0, fs = 0;
    int tr = 0;
    FontInfo* font = nullptr;
};

struct Operand {
    uint8_t k;  // 0 num, 1 name, 2 str, 3 hex, 4 arr, 5 dict, 6 other
    double n;
    std::string_view s;
    uint32_t a0, an;
    Obj obj;
};


class Interp {
public:
    Interp(Document& doc, PageDL& out, const InterpOptions& opt) : doc_(doc), out_(out), opt_(opt), tmp_(1 << 16) {
        if (opt.color) color_ = opt.color;
        else { ownColor_ = std::make_shared<ColorStore>(doc); color_ = ownColor_.get(); }
    }

    bool cancelled() const { return cancelled_; }

    void runPage(const Page& pg) {
        out_.dls.emplace_back();
        {   // box frame: the page box with a full page of margin on every side
            double w = pg.box[2] - pg.box[0], h = pg.box[3] - pg.box[1];
            out_.dls[0].setFrame(pg.box[0] - w, pg.box[1] - h, pg.box[2] + w, pg.box[3] + h);
            pageFrame_[0] = pg.box[0] - w; pageFrame_[1] = pg.box[1] - h;
            pageFrame_[2] = pg.box[2] + w; pageFrame_[3] = pg.box[3] + h;
        }
        Mat ctm;  // DL space = PDF user space of the page (y up)
        runContents(pg, ctm);
        if (opt_.annotations) runAnnotations(pg, ctm);
        drainTiles();
    }

private:
    void runContents(const Page& pg, const Mat& ctm) {
        const Obj* c = pg.dict->get("Contents");
        if (!c) return;
        Obj co = doc_.resolve(*c);
        if (co.t != ObjType::Strm && co.t != ObjType::Arr) {
            problem(kProblemMissingContent);
            return;
        }
        // One stream at a time, never the whole page contents at once (a map page can hold 90 MB of them).
        ContentChain chain(doc_, co.t == ObjType::Arr ? &co.a->v : nullptr, co.t == ObjType::Strm ? co.s : nullptr,
                           opt_.progress, opt_.progressUser);
        const uint8_t* p = nullptr;
        size_t n = 0;
        if (chain.next(p, n, false)) {
            GState g;
            g.ctm = ctm;
            g.fillCS = g.strokeCS = &g_gray;
            run(p, n, pg.resources, 0, g, 0, 0, false, &chain);
        }
        out_.st.decodeMs += chain.ms;
        out_.st.contentBytes += chain.bytes;
        if (chain.missing) problem(kProblemMissingContent);
        if (chain.damaged) problem(kProblemStreamData);
    }

    // PDF 12.5.5: draw the normal appearance of each visible annotation. The appearance form's BBox,
    // transformed by its Matrix, is mapped onto the annotation's Rect (matrix A), then the page CTM.
    void runAnnotations(const Page& pg, const Mat& ctm) {
        const Obj* ao = pg.dict->get("Annots");
        if (!ao) return;
        Obj arr = doc_.resolve(*ao);
        if (arr.t != ObjType::Arr) return;
        for (size_t i = 0; i < arr.a->v.size() && i < 100000; ++i) {
            const Dict* ad = doc_.dictOf(arr.a->v[i]);
            if (!ad) continue;
            int flags = 0;
            if (const Obj* f = ad->get("F")) flags = int(doc_.resolve(*f).num());
            const bool shown = opt_.intent == kIntentView ? (flags & (2 | 32)) == 0  // not Hidden or NoView
                                                          : (flags & (2 | 4)) == 4;  // Print, not Hidden
            if (!shown) continue;
            const Obj* st = ad->get("Subtype");
            const Obj sub = st ? doc_.resolve(*st) : Obj();
            if (sub.isName("Popup")) continue;
            if (opt_.formsOnly && !sub.isName("Widget")) continue;
            const Dict* ap = ad->get("AP") ? doc_.dictOf(*ad->get("AP")) : nullptr;
            const Obj* n = ap ? ap->get("N") : nullptr;
            if (!n) continue;  // no appearance (generating one per subtype is a later step)
            Obj no = doc_.resolve(*n);
            uint64_t key = n->t == ObjType::Ref ? n->ref.num : 0;
            if (no.t == ObjType::Dct) {  // appearance states: pick /AS
                const Obj* as = ad->get("AS");
                Obj asn = as ? doc_.resolve(*as) : Obj{};
                if (asn.t != ObjType::Name) continue;
                const Obj* e = no.d->get(asn.str());
                if (!e) continue;
                key = e->t == ObjType::Ref ? e->ref.num : 0;
                no = doc_.resolve(*e);
            }
            if (no.t != ObjType::Strm) continue;
            if (!key) key = uint64_t(reinterpret_cast<uintptr_t>(no.s));
            const Dict* sd = no.s->dict;
            double rect[4];
            if (!numArray(ad->get("Rect"), rect, 4)) continue;
            if (rect[0] > rect[2]) std::swap(rect[0], rect[2]);
            if (rect[1] > rect[3]) std::swap(rect[1], rect[3]);
            double bb[4], m6[6] = {1, 0, 0, 1, 0, 0};
            if (!numArray(sd->get("BBox"), bb, 4)) continue;
            numArray(sd->get("Matrix"), m6, 6);
            Mat fm{m6[0], m6[1], m6[2], m6[3], m6[4], m6[5]};
            float tb[4];
            transformBox(fm, std::min(bb[0], bb[2]), std::min(bb[1], bb[3]), std::max(bb[0], bb[2]), std::max(bb[1], bb[3]), tb);
            double bw = double(tb[2]) - tb[0], bh = double(tb[3]) - tb[1];
            Mat A;
            A.a = bw > 1e-9 ? (rect[2] - rect[0]) / bw : 1;
            A.d = bh > 1e-9 ? (rect[3] - rect[1]) / bh : 1;
            A.e = rect[0] - tb[0] * A.a;
            A.f = rect[1] - tb[1] * A.d;
            Ctx c;
            c.dl = 0;
            c.res = pg.resources;
            c.gs.ctm = A.mul(ctm);
            c.gs.fillCS = c.gs.strokeCS = &g_gray;
            uint16_t ocg = 0;
            if (const Obj* oc = ad->get("OC")) ocg = ocgForEntry(*oc);
            if (const Obj* oc = sd->get("OC")) ocg = ocgNest(ocg, ocgForEntry(*oc));
            out_.st.annots++;
            formXObject(c, key, no, sd, ocg);
        }
    }

    bool numArray(const Obj* o, double* v, int n) {
        if (!o) return false;
        Obj a = doc_.resolve(*o);
        if (a.t != ObjType::Arr || a.a->v.size() < size_t(n)) return false;
        for (int i = 0; i < n; ++i) {
            v[i] = doc_.resolve(a.a->v[size_t(i)]).num();
            if (!std::isfinite(v[i])) return false;
        }
        return true;
    }

private:
    Document& doc_;
    ColorStore* color_ = nullptr;
    std::shared_ptr<ColorStore> ownColor_;  // shared with type 1 shadings, which convert colours when drawn
    PageDL& out_;
    const InterpOptions& opt_;
    bool cancelled_ = false;
    uint32_t cancelTick_ = 0;
    std::pmr::monotonic_buffer_resource tmp_;
    std::unordered_map<const Dict*, std::unique_ptr<FontInfo>> fonts_;
    std::map<std::pair<const Dict*, std::string>, std::unique_ptr<CSInfo>> cs_;
    // Paints and matrices repeat. Paints: open addressing over out_.paints (index + 1 per slot, at most half
    // full), a few bytes per paint where a node-based map took ~60. Matrices: a small direct-mapped table per
    // DL (mat index + 1), which finds repeats without growing with every distinct matrix.
    std::vector<uint32_t> paintSlots_;
    static constexpr size_t kMatSlots = 512;
    std::vector<std::array<uint32_t, kMatSlots>> matSlots_;
    std::map<std::vector<float>, uint16_t> dashIdx_;
    std::map<std::tuple<uint64_t, uint32_t, uint32_t, float>, uint32_t> formCache_;
    std::unordered_map<uint32_t, uint16_t> ocgIdx_;
    std::unordered_map<uint32_t, uint16_t> ocgPair_;  // (outer << 16 | inner) -> nested index
    std::vector<uint64_t> activeForms_;
    double pageFrame_[4] = {-1e4, -1e4, 1e4, 1e4};
    int compat_ = 0;  // BX/EX nesting: unknown operators are allowed inside

    LAMINA_NOINLINE void problem(uint32_t bit) { out_.problems |= bit; }
    // A token longer than three characters: an operand keyword, or an unknown operator.
    LAMINA_NOINLINE void longToken(std::string_view t) {
        if (t != "true" && t != "false" && t != "null") otherOperator(0);
    }
    // An operator the interpreter does not execute: valid ones are ignored, others are syntax errors unless
    // inside BX/EX. 'k' is the operator's packed name (K), 0 for one longer than three characters.
    LAMINA_NOINLINE void otherOperator(uint32_t k) {
        switch (k) {
            case K("BX"): ++compat_; return;
            case K("EX"): if (compat_ > 0) --compat_; return;
            case K("d0"): case K("d1"): case K("MP"): case K("DP"): case K("ID"): case K("EI"): return;
            default: if (compat_ == 0) problem(kProblemSyntax); return;
        }
    }

    // per-run state (saved/restored around recursion)
    struct Ctx {
        uint32_t dl;
        const Dict* res;
        std::vector<GState> stack;
        GState gs;
        SysVec<uint8_t> verbs;  // the path being built: from the system once large (see system_pages.h)
        SysVec<float> pts;
        double cx = 0, cy = 0, sx = 0, sy = 0;  // current & subpath start (user space)
        bool clipPending = false, clipEO = false;
        bool inText = false;
        Mat tm, tlm;
        std::vector<uint16_t> mc;  // marked content stack (ocg index or 0)
        std::vector<int32_t> mcids;  // marked content stack: MCID or -1
        int32_t mcid = -1;           // innermost MCID
        bool uncolored = false;    // uncoloured tiling-pattern cell: colour operators are ignored
        Mat baseCtm;               // CTM at the start of this content stream (pattern space parent)
        uint16_t ocg = 0;
        int depth = 0;
    };

    Operand ops_[64];
    int nops_ = 0;
    std::vector<Operand> arr_;
    std::string sbuf_;

    // Dash pattern in DL units for the current CTM scale, interned (1-based; 0 = solid).
    uint16_t dashIndex(const std::vector<float>& user, float phase, float scale) {
        std::vector<float> key;
        key.reserve(user.size() + 1);
        key.push_back(phase * scale);
        for (float v : user) key.push_back(v * scale);
        auto it = dashIdx_.find(key);
        if (it != dashIdx_.end()) return it->second;
        if (out_.dashes.size() >= 65535) {
            out_.dropped |= kDropDashCount;
            return 0;
        }
        DashPattern dp;
        dp.phase = key[0];
        dp.len.assign(key.begin() + 1, key.end());
        out_.dashes.push_back(std::move(dp));
        uint16_t idx = uint16_t(out_.dashes.size());
        dashIdx_.emplace(std::move(key), idx);
        return idx;
    }
    // PDF 8.4.3.6: an empty array means solid; odd counts repeat; all zero is invalid (treated as solid).
    static void setDash(GState& g, const std::vector<float>& arr, float phase) {
        g.dashUser.clear();
        double sum = 0;
        for (float v : arr) {
            if (!(v >= 0) || v > 1e9f) return;  // negative/NaN: invalid, solid
            sum += v;
        }
        if (arr.empty() || sum <= 0) return;
        g.dashUser = arr;
        if (arr.size() % 2) g.dashUser.insert(g.dashUser.end(), arr.begin(), arr.end());
        g.dashPhaseUser = std::isfinite(phase) ? phase : 0;
    }

    uint32_t paintIndex(const Paint& p) {
        if (paintSlots_.size() < (out_.paints.size() + 1) * 2) {  // grow (and rehash) at half full
            std::vector<uint32_t>(std::max<size_t>(64, paintSlots_.size() * 2), 0).swap(paintSlots_);
            const size_t mask = paintSlots_.size() - 1;
            for (uint32_t i = 0; i < out_.paints.size(); ++i) {
                size_t h = PaintHash{}(out_.paints[i]) & mask;
                while (paintSlots_[h]) h = (h + 1) & mask;
                paintSlots_[h] = i + 1;
            }
        }
        const size_t mask = paintSlots_.size() - 1;
        size_t h = PaintHash{}(p) & mask;
        for (; paintSlots_[h]; h = (h + 1) & mask)
            if (out_.paints[paintSlots_[h] - 1] == p) return paintSlots_[h] - 1;
        const uint32_t i = uint32_t(out_.paints.size());
        out_.paints.push_back(p);
        paintSlots_[h] = i + 1;
        return i;
    }
    uint32_t matIndex(uint32_t dli, const Mat& m) {
        static_assert(sizeof(Mat) == 6 * sizeof(double));
        DL& dl = out_.dls[dli];
        if (matSlots_.size() <= dli) matSlots_.resize(size_t(dli) + 1, std::array<uint32_t, kMatSlots>{});
        uint64_t h = 0;
        const double* v = &m.a;
        for (int k = 0; k < 6; ++k) {
            uint64_t bits;
            memcpy(&bits, v + k, 8);
            h = (h ^ bits) * 0x9E3779B97F4A7C15ull;
        }
        uint32_t& slot = matSlots_[dli][(h >> 32) & (kMatSlots - 1)];
        if (slot && memcmp(&dl.mats[slot - 1], &m, sizeof(Mat)) == 0) return slot - 1;
        const uint32_t i = uint32_t(dl.mats.size());
        dl.mats.push_back(m);
        slot = i + 1;
        return i;
    }

    double num(int i) const { return i < nops_ && ops_[i].k == 0 ? ops_[i].n : 0; }
    // Small enum operands (cap, join, types): out of range or NaN -> 0.
    static uint8_t small(double v, int hi) { return v >= 0 && v <= hi ? uint8_t(v) : 0; }

    // ------------------------------------------------------------- paths
    void addPt(Ctx& c, double x, double y) {
        const Mat& m = c.gs.ctm;
        c.pts.push_back(float(m.a * x + m.c * y + m.e));
        c.pts.push_back(float(m.b * x + m.d * y + m.f));
    }

    // Consecutive 2-point solid strokes (m x y l x y S) with one paint are kept in one Segments command:
    // the raster then strokes them directly, without decoding a path per stroke or compositing each one.
    struct SegRun {
        bool valid = false;
        uint32_t dl = 0;
        uint16_t ocg = 0;
        uint32_t start = 0;  // first float of the run in DL::segs
        uint32_t count = 0;
        Paint paint;
        float hw = 0;  // half stroke width plus reach, for the command box
        float x0 = 0, y0 = 0, x1 = 0, y1 = 0;
    } segs_;
    static constexpr uint32_t kSegRunMax = 1024;  // keeps each command's box local

    void flushSegments() {
        SegRun& r = segs_;
        if (!r.valid) return;
        DL& dl = out_.dls[r.dl];
        Cmd cmd{Op::Segments, kStroke, r.ocg, paintIndex(r.paint), r.start, r.count, 0, {}};
        dl.setBox(cmd, r.x0 - r.hw, r.y0 - r.hw, r.x1 + r.hw, r.y1 + r.hw);
        dl.cmds.push_back(cmd);
        out_.st.paths += r.count;
        out_.st.segments += r.count;
        r.valid = false;
    }

    // A single solid stroked segment: appends it to the pending run (or starts a new one).
    void appendSegment(Ctx& c, DL& dl) {
        Paint p = c.gs.paint;
        p.width = c.gs.lineWidthUser * float(c.gs.ctm.scale());
        p.fill = 0;
        p.dash = 0;
        p.fillShade = 0;
        p.strokeShade = 0;
        const float hw = std::max(p.width, 0.f) * 0.5f * strokeReach(p);
        const float ax = c.pts[0], ay = c.pts[1], bx = c.pts[2], by = c.pts[3];
        const float sx0 = std::min(ax, bx), sx1 = std::max(ax, bx);
        const float sy0 = std::min(ay, by), sy1 = std::max(ay, by);
        SegRun& r = segs_;
        if (r.valid) {
            bool flush = r.dl != c.dl || r.ocg != c.ocg || !(r.paint == p) || r.count >= kSegRunMax;
            if (!flush) {  // a segment far from the run's own box starts a new run
                // The run's own extent (or a few stroke widths, for zero-length dots) sets the reach.
                const double d = std::max({double(r.x1 - r.x0), double(r.y1 - r.y0), 4.0 * double(r.hw), 1e-3});
                const double gx = std::max(0.0, std::max(double(r.x0) - sx1, double(sx0) - r.x1));
                const double gy = std::max(0.0, std::max(double(r.y0) - sy1, double(sy0) - r.y1));
                flush = gx > d || gy > d;
            }
            if (flush) flushSegments();
        }
        if (!r.valid) {
            r.valid = true;
            r.dl = c.dl;
            r.ocg = c.ocg;
            r.paint = p;
            r.hw = hw;
            r.start = uint32_t(dl.segs.size());
            r.count = 0;
            r.x0 = sx0; r.y0 = sy0; r.x1 = sx1; r.y1 = sy1;
        } else {
            r.x0 = std::min(r.x0, sx0); r.y0 = std::min(r.y0, sy0);
            r.x1 = std::max(r.x1, sx1); r.y1 = std::max(r.y1, sy1);
        }
        dl.segs.push_back(ax);
        dl.segs.push_back(ay);
        dl.segs.push_back(bx);
        dl.segs.push_back(by);
        ++r.count;
    }

    void emitPath(Ctx& c, uint8_t flags) {
        DL& dl = out_.dls[c.dl];
        if (c.verbs.empty() || (!(flags & (kFill | kStroke)) && !c.clipPending)) {  // "n" without clip: discard
            flushSegments();
            c.clipPending = false;
            c.verbs.clear();
            c.pts.clear();
            return;
        }
        // Fast path: one solid stroked segment, no clip, no dash, no pattern (m x y l x y S). Only opaque
        // Normal strokes: grouping them into one composite is exact for what the eye sees, while
        // semi-transparent or blended strokes would compound differently than when painted one by one.
        if (flags == kStroke && !c.clipPending && c.verbs.size() == 2 && c.pts.size() == 4 &&
            c.verbs[0] == uint8_t(Verb::Move) && c.verbs[1] == uint8_t(Verb::Line) &&
            c.gs.dashUser.empty() && !c.gs.strokePattern && (c.gs.paint.stroke >> 24) == 0xff &&
            c.gs.paint.blend == 0) {
            appendSegment(c, dl);
            c.verbs.clear();
            c.pts.clear();
            return;
        }
        flushSegments();
        uint32_t v0 = uint32_t(dl.verbs.size()), p0 = uint32_t(dl.pts.size() / 2);
        dl.verbs.insert(dl.verbs.end(), c.verbs.begin(), c.verbs.end());
        dl.pts.insert(dl.pts.end(), c.pts.begin(), c.pts.end());
        float x0 = FLT_MAX, y0 = FLT_MAX, x1 = -FLT_MAX, y1 = -FLT_MAX;
        for (size_t i = 0; i + 1 < c.pts.size(); i += 2) {
            x0 = std::min(x0, c.pts[i]);
            x1 = std::max(x1, c.pts[i]);
            y0 = std::min(y0, c.pts[i + 1]);
            y1 = std::max(y1, c.pts[i + 1]);
        }
        uint64_t segs = 0, curves = 0;
        for (uint8_t v : c.verbs) {
            segs += (v == uint8_t(Verb::Line) || v == uint8_t(Verb::Cubic));
            curves += v == uint8_t(Verb::Cubic);
        }
        if (flags & (kFill | kStroke)) {
            Paint p = c.gs.paint;
            p.width = c.gs.lineWidthUser * float(c.gs.ctm.scale());
            if (!(flags & kStroke)) {
                p.stroke = 0;
                p.width = 0;
                p.cap = p.join = 0;
                p.miter = 10;
            } else if (!c.gs.dashUser.empty()) {
                p.dash = dashIndex(c.gs.dashUser, c.gs.dashPhaseUser, float(c.gs.ctm.scale()));
            }
            if (!(flags & kFill)) p.fill = 0;
            if (!(flags & kFill) || !c.gs.fillPattern) p.fillShade = 0;
            if (!(flags & kStroke) || !c.gs.strokePattern) p.strokeShade = 0;
            if (flags & kFill && c.gs.fillPattern) flags |= kPatternFill;
            float hw = (flags & kStroke) ? std::max(p.width, 0.f) * 0.5f * strokeReach(p) : 0.f;
            Cmd cmd{Op::Path, flags, c.ocg, paintIndex(p), v0, uint32_t(c.verbs.size()), p0, {}};
            dl.setBox(cmd, x0 - hw, y0 - hw, x1 + hw, y1 + hw);
            dl.cmds.push_back(cmd);
            out_.st.paths++;
            out_.st.segments += segs;
            out_.st.curves += curves;
        }
        if (c.clipPending) {
            const uint8_t cf = uint8_t((c.clipEO ? kClipEvenOdd : 0) | (c.gs.clipDepth > c.gs.clipLevel ? kClipJoin : 0));
            Cmd cmd{Op::ClipPush, cf, c.ocg, 0, v0, uint32_t(c.verbs.size()), p0, {}};
            dl.setBox(cmd, x0, y0, x1, y1);
            dl.cmds.push_back(cmd);
            c.gs.clipDepth++;
            out_.st.clips++;
            c.clipPending = false;
        }
        c.verbs.clear();
        c.pts.clear();
        if (opt_.compact && c.dl == 0 && dl.pts.size() >= opt_.compactBatchPts) compactPartial(dl);
    }

    void popClips(Ctx& c, int toDepth) {
        flushSegments();
        DL& dl = out_.dls[c.dl];
        while (c.gs.clipDepth > toDepth) {
            Cmd cmd{Op::ClipPop, 0, 0, 0, 0, 0, 0, {32767, 32767, -32768, -32768}};
            dl.cmds.push_back(cmd);
            c.gs.clipDepth--;
        }
    }

    // ------------------------------------------------------------- color
    CSInfo* colorSpace(const Ctx& c, std::string_view name) {
        if (name == "DeviceGray" || name == "G" || name == "CalGray") return &g_gray;
        if (name == "DeviceRGB" || name == "RGB" || name == "CalRGB") return &g_rgb;
        if (name == "DeviceCMYK" || name == "CMYK") return &g_cmyk;
        if (name == "Pattern") return &g_pattern;
        auto key = std::make_pair(c.res, std::string(name));
        auto it = cs_.find(key);
        if (it != cs_.end()) return it->second.get();
        auto info = std::make_unique<CSInfo>();
        const Dict* csd = nullptr;
        if (c.res)
            if (const Obj* o = c.res->get("ColorSpace")) csd = doc_.dictOf(*o);
        Obj def = csd && csd->get(name) ? doc_.resolve(*csd->get(name)) : Obj();
        if (def.isNull()) problem(kProblemResource);
        describe(def, *info, 0);
        CSInfo* r = info.get();
        cs_.emplace(key, std::move(info));
        return r;
    }

    void describe(const Obj& def, CSInfo& info, int depth) { color_->describe(def, info, depth); }

    // Colour components in 'cs' -> opaque ABGR.
    uint32_t csToRGB(const CSInfo* cs, const float* v, int depth = 0) const { return color_->toRGBA(cs, v, depth); }

    // Initial colour after cs/CS (8.6.5.x): 0 in each component, 1.0 for Separation/DeviceN, black CMYK.
    uint32_t initialColor(const CSInfo* cs) const {
        float v[32] = {0};
        if (cs->kind == CSKind::Sep || cs->kind == CSKind::N) std::fill(v, v + 32, 1.f);
        if (cs->kind == CSKind::CMYK) v[3] = 1;
        if (cs->kind == CSKind::Pattern) return 0;
        return csToRGB(cs, v) & 0x00ffffffu;
    }

    // scn/SCN with a pattern name. Shading patterns resolve to PageDL::shadings; pattern space maps to the
    // default space of the current content stream (its CTM at the start). Tiling patterns: not yet.
    uint16_t patternShade(Ctx& c, bool fill = true) {
        std::string_view name;
        for (int i = 0; i < nops_; ++i)
            if (ops_[i].k == 1) name = ops_[i].s;
        if (name.empty()) return 0;
        const Obj* po = c.res ? c.res->get("Pattern") : nullptr;
        const Dict* pd = po ? doc_.dictOf(*po) : nullptr;
        const Obj* e = pd ? pd->get(name) : nullptr;
        const Dict* d = e ? doc_.dictOf(*e) : nullptr;
        if (!d) {
            problem(kProblemResource);
            return 0;
        }
        const Obj* pt = d->get("PatternType");
        if (pt && doc_.resolve(*pt).num() == 1) return tilingRef(c, *e, fill);
        if (!pt || doc_.resolve(*pt).num() != 2) return 0;
        const Obj* sh = d->get("Shading");
        if (!sh) return 0;
        double m6[6] = {1, 0, 0, 1, 0, 0};
        numArray(d->get("Matrix"), m6, 6);
        Mat pm{m6[0], m6[1], m6[2], m6[3], m6[4], m6[5]};
        return shadingRef(c, *sh, pm.mul(c.baseCtm), true);
    }

    // Tiling pattern (8.7.3): the cell content becomes a sub-DL in pattern space. Uncoloured cells
    // (PaintType 2) are drawn in the current colour with colour operators ignored.
    std::map<std::tuple<uint64_t, double, double, double, double, double, double, uint32_t>, uint16_t> tileIdx_;
    static constexpr int kMaxTileDepth = 64;  // tiling patterns nested in tiling patterns
    int tileDepth_ = 0;                       // of the cell being interpreted
    struct PendingTile {
        const Stream* s;
        const Dict* res;
        uint32_t dl;
        GState g0;
        bool uncolored;
        int tileDepth;
        std::vector<uint64_t> chain;  // forms and patterns it is drawn from: a cycle back to them is cut
    };
    std::vector<PendingTile> pendingTiles_;

    // Interprets the cells of the tiling patterns met so far, and of those they use in turn.
    void drainTiles() {
        flushSegments();
        for (size_t i = 0; i < pendingTiles_.size(); ++i) {
            PendingTile t = std::move(pendingTiles_[i]);
            std::vector<uint64_t> forms = std::move(activeForms_);
            activeForms_ = std::move(t.chain);
            tileDepth_ = t.tileDepth;
            // No BBox clip in the cell: the rasterizer clips each copy itself (a pixel-snapped rect clip here
            // would drop partial pixels of cells only a pixel or two wide).
            runForm(t.s, t.res, t.dl, t.g0, 1, nullptr, Mat{}, t.uncolored);
            activeForms_ = std::move(forms);
        }
        pendingTiles_.clear();
        tileDepth_ = 0;
    }

    uint16_t tilingRef(Ctx& c, const Obj& ref, bool fill) {
        Obj po = doc_.resolve(ref);
        if (po.t != ObjType::Strm) return 0;
        if (out_.shadings.size() >= 65000 || tileDepth_ >= kMaxTileDepth) {
            out_.dropped |= tileDepth_ >= kMaxTileDepth ? kDropPatternDepth : kDropShadingCount;
            return 0;
        }
        const Dict* d = po.s->dict;
        double m6[6] = {1, 0, 0, 1, 0, 0}, bb[4], xs = 0, ys = 0;
        numArray(d->get("Matrix"), m6, 6);
        if (!numArray(d->get("BBox"), bb, 4)) return 0;
        if (const Obj* o = d->get("XStep")) xs = doc_.resolve(*o).num();
        if (const Obj* o = d->get("YStep")) ys = doc_.resolve(*o).num();
        if (!(std::fabs(xs) > 1e-9) || !(std::fabs(ys) > 1e-9) || !std::isfinite(xs) || !std::isfinite(ys)) return 0;
        int paintType = d->get("PaintType") ? int(doc_.resolve(*d->get("PaintType")).num()) : 1;
        uint32_t colour = paintType == 2 ? ((fill ? c.gs.paint.fill : c.gs.paint.stroke) | 0xff000000u) : 0;
        Mat pm{m6[0], m6[1], m6[2], m6[3], m6[4], m6[5]};
        Mat full = pm.mul(c.baseCtm);
        uint64_t key = ref.t == ObjType::Ref ? ref.ref.num : uint64_t(reinterpret_cast<uintptr_t>(d));
        auto ck = std::make_tuple(key, full.a, full.b, full.c, full.d, full.e, full.f, colour);
        if (auto it = tileIdx_.find(ck); it != tileIdx_.end()) return it->second;
        if (std::find(activeForms_.begin(), activeForms_.end(), key) != activeForms_.end()) return 0;
        Shading S;
        S.type = Shading::kTiling;
        S.m = full;
        S.hasBBox = 1;
        S.bbox[0] = float(std::min(bb[0], bb[2])); S.bbox[1] = float(std::min(bb[1], bb[3]));
        S.bbox[2] = float(std::max(bb[0], bb[2])); S.bbox[3] = float(std::max(bb[1], bb[3]));
        S.xstep = float(xs); S.ystep = float(ys);
        const Dict* fres = c.res;
        if (const Obj* r = d->get("Resources"))
            if (const Dict* rd = doc_.dictOf(*r)) fres = rd;
        uint32_t sub = uint32_t(out_.dls.size());
        out_.dls.emplace_back();
        {
            double w = std::max(S.bbox[2] - S.bbox[0], S.bbox[3] - S.bbox[1]);
            out_.dls[sub].setFrame(S.bbox[0] - w, S.bbox[1] - w, S.bbox[2] + w, S.bbox[3] + w);
        }
        GState g0;  // a pattern starts from the default graphics state (not the current one)
        g0.fillCS = g0.strokeCS = &g_gray;
        if (paintType == 2) {
            g0.paint.fill = g0.paint.stroke = colour;
        }
        // The cell is interpreted later, from the top of the stack (drainTiles): it starts from the default
        // graphics state in its own space, so nothing of the current state is needed, and patterns nested
        // dozens of levels deep cost no stack.
        std::vector<uint64_t> chain = activeForms_;
        chain.push_back(key);
        pendingTiles_.push_back({po.s, fres, sub, g0, paintType == 2, tileDepth_ + 1, std::move(chain)});
        S.cell = sub;
        out_.shadings.push_back(std::move(S));
        uint16_t r = uint16_t(out_.shadings.size());
        tileIdx_.emplace(ck, r);
        return r;
    }

    // ------------------------------------------------------------- shadings
    std::map<std::tuple<uint64_t, double, double, double, double, double, double, bool>, uint16_t> shadeIdx_;

    struct MeshV { float x, y; float c[8]; };
    // Bit reader over mesh data: the whole decoded stream, or a window over a Flate stream inflated as read.
    struct MeshBits {
        const uint8_t* p;
        size_t n, bit = 0;
        InflatePipe* src = nullptr;
        std::vector<uint8_t> win;
        bool has(int k) {
            while (bit + size_t(k) > n * 8 && src && more(size_t(k))) {}
            return bit + size_t(k) <= n * 8;
        }
        // Drops the bytes read and appends more of the stream (at least enough for k bits when there are).
        bool more(size_t k) {
            const size_t used = bit >> 3;
            win.erase(win.begin(), win.begin() + ptrdiff_t(used));
            bit -= used * 8;
            const size_t keep = win.size();
            const size_t want = std::max<size_t>(size_t(1) << 20, (bit + k + 7) / 8 - keep + 4096);
            win.resize(keep + want);
            const size_t got = src->read(win.data() + keep, want);
            win.resize(keep + got);
            p = win.data();
            n = win.size();
            if (got == 0) src = nullptr;
            return got > 0;
        }
        double get(int k) {  // k <= 32, normalized to [0, 1]
            return k ? double(raw(k)) / double((uint64_t(1) << k) - 1) : 0.0;
        }
        uint32_t raw(int k) {  // k <= 32
            if (k <= 0) return 0;
            const size_t at = bit >> 3;
            if (at + 8 <= n) {  // the next 64 bits at once
                uint64_t w = 0;
                for (int i = 0; i < 8; ++i) w = w << 8 | p[at + size_t(i)];
                const uint32_t v = uint32_t((w << (bit & 7)) >> (64 - k));
                bit += size_t(k);
                return v;
            }
            uint32_t v = 0;
            for (int i = 0; i < k; ++i, ++bit) v = v << 1 | ((p[bit >> 3] >> (7 - (bit & 7))) & 1);
            return v;
        }
        void align() { bit = (bit + 7) & ~size_t(7); }
    };

    // Resolves a shading into PageDL::shadings (m: shading space -> DL space). Returns 1 + index, 0 if
    // unsupported. 'pattern': used as a shading pattern (Background applies).
    uint16_t shadingRef(Ctx& c, const Obj& ref, const Mat& m, bool pattern) {
        Obj sh = doc_.resolve(ref);
        const Dict* d = sh.t == ObjType::Strm ? sh.s->dict : sh.t == ObjType::Dct ? sh.d : nullptr;
        if (!d) return 0;
        uint64_t key = ref.t == ObjType::Ref ? ref.ref.num : uint64_t(reinterpret_cast<uintptr_t>(d));
        auto ck = std::make_tuple(key, m.a, m.b, m.c, m.d, m.e, m.f, pattern);
        if (auto it = shadeIdx_.find(ck); it != shadeIdx_.end()) return it->second;
        uint16_t r = buildShading(c, sh, d, m, pattern);
        shadeIdx_.emplace(ck, r);
        return r;
    }

    uint16_t buildShading(Ctx& c, const Obj& sh, const Dict* d, const Mat& m, bool pattern) {
        if (out_.shadings.size() >= 65000) {
            out_.dropped |= kDropShadingCount;
            return 0;
        }
        Shading S;
        S.type = small(d->get("ShadingType") ? doc_.resolve(*d->get("ShadingType")).num() : 0, 255);
        if (S.type < 1 || S.type > 7) return 0;
        S.m = m;
        CSInfo cs;
        if (const Obj* cso = d->get("ColorSpace")) {
            Obj cv = doc_.resolve(*cso);
            if (cv.t == ObjType::Name && cv.str() != "DeviceGray" && cv.str() != "DeviceRGB" && cv.str() != "DeviceCMYK" &&
                cv.str() != "Pattern")
                cs = *colorSpace(c, cv.str());  // non-standard: a resource name
            else
                describe(cv, cs, 0);
        }
        if (cs.kind == CSKind::Pattern) return 0;
        std::unique_ptr<PdfFunction> fn;
        if (const Obj* fo = d->get("Function")) {
            fn = PdfFunction::parse(doc_, *fo);
            if (!fn) return 0;
        }
        auto colorOf = [&](const float* comp) -> uint32_t {
            if (!fn) return csToRGB(&cs, comp);
            float out[32] = {0};
            fn->eval(comp, out);
            return csToRGB(&cs, out);
        };
        double v[8];
        if (pattern && numArray(d->get("Background"), v, std::max(1, cs.comps))) {
            float f[8];
            for (int i = 0; i < cs.comps && i < 8; ++i) f[i] = float(v[i]);
            S.hasBackground = 1;
            S.background = csToRGB(&cs, f);
        }
        if (numArray(d->get("BBox"), v, 4)) {
            S.hasBBox = 1;
            S.bbox[0] = float(std::min(v[0], v[2])); S.bbox[1] = float(std::min(v[1], v[3]));
            S.bbox[2] = float(std::max(v[0], v[2])); S.bbox[3] = float(std::max(v[1], v[3]));
        }
        double dom[4] = {0, 1, 0, 1};
        if (S.type == 1) {
            if (!fn || fn->nIn != 2) return 0;
            numArray(d->get("Domain"), dom, 4);
            double fm[6] = {1, 0, 0, 1, 0, 0};
            numArray(d->get("Matrix"), fm, 6);
            S.fmat = {fm[0], fm[1], fm[2], fm[3], fm[4], fm[5]};
            for (int i = 0; i < 4; ++i) S.domain[i] = float(dom[i]);
            struct Fn final : Shading::Func {
                std::shared_ptr<ColorStore> keep;  // the interpreter's own store, when it made one
                const ColorStore* store = nullptr;
                CSInfo cs;
                std::unique_ptr<PdfFunction> fn;
                uint32_t color(const float* in) const override {
                    float out[32] = {0};
                    fn->eval(in, out);
                    return store->toRGBA(&cs, out);
                }
                void colors(const float* in, int n, uint32_t* out) const override {
                    constexpr int kChunk = 64;
                    float o[kChunk * 32];
                    const int k = fn->nOut;
                    for (int i = 0; i < n; i += kChunk) {
                        const int m = std::min(kChunk, n - i);
                        std::fill(o, o + m * k, 0.f);
                        fn->evalBatch(in + 2 * i, o, m);
                        for (int j = 0; j < m; ++j) out[i + j] = store->toRGBA(&cs, o + j * k);
                    }
                }
            };
            auto f = std::make_shared<Fn>();
            f->keep = ownColor_;
            f->store = color_;
            f->cs = cs;
            f->fn = std::move(fn);
            S.func = std::move(f);
        } else if (S.type == 2 || S.type == 3) {
            int nco = S.type == 2 ? 4 : 6;
            if (!numArray(d->get("Coords"), v, nco)) return 0;
            for (int i = 0; i < nco; ++i) S.coords[i] = float(v[i]);
            if (S.type == 3 && (v[2] < 0 || v[5] < 0)) return 0;
            double t01[2] = {0, 1};
            numArray(d->get("Domain"), t01, 2);
            if (const Obj* e = d->get("Extend")) {
                Obj ea = doc_.resolve(*e);
                if (ea.t == ObjType::Arr && ea.a->v.size() >= 2) {
                    Obj e0 = doc_.resolve(ea.a->v[0]), e1 = doc_.resolve(ea.a->v[1]);
                    S.extend0 = e0.t == ObjType::Bool && e0.b;
                    S.extend1 = e1.t == ObjType::Bool && e1.b;
                }
            }
            if (!fn) return 0;
            fillLut(S, colorOf, float(t01[0]), float(t01[1]));
        } else {
            if (sh.t != ObjType::Strm) return 0;
            if (!decodeMesh(sh.s, d, S, cs, fn.get(), colorOf)) return 0;
            if (S.tri.empty() && S.lattice.empty()) return 0;
        }
        out_.shadings.push_back(std::move(S));
        return uint16_t(out_.shadings.size());
    }

    template <class F>
    void fillLut(Shading& S, F& colorOf, float t0, float t1) {
        S.lut.resize(512);
        for (int i = 0; i < 512; ++i) {
            float t = t0 + (t1 - t0) * float(i) / 511.f;
            S.lut[size_t(i)] = colorOf(&t);
        }
    }

    // Types 4-7: vertex data -> triangles in shading space. Patches are tessellated on an N x N grid.
    template <class F>
    bool decodeMesh(const Stream* st, const Dict* d, Shading& S, const CSInfo& cs, PdfFunction* fn, F& colorOf) {
        auto inum = [&](const char* k) { const Obj* o = d->get(k); return o ? int(doc_.resolve(*o).num()) : 0; };
        int bpc = inum("BitsPerCoordinate"), bpcomp = inum("BitsPerComponent"), bpf = inum("BitsPerFlag");
        int nc = fn ? 1 : cs.comps;
        if (bpc < 1 || bpc > 32 || bpcomp < 1 || bpcomp > 16 || nc < 1 || nc > 8) return false;
        if (S.type != 5 && bpf != 2 && bpf != 4 && bpf != 8) return false;
        double dec[20];
        if (!numArray(d->get("Decode"), dec, 4 + 2 * nc)) return false;
        // A Flate stream is inflated as it is read (meshes of millions of vertices hold hundreds of MB).
        std::vector<uint8_t> data;
        std::unique_ptr<InflatePipe> reader;
        if (st->len >= ContentChain::kPipeMin) reader = InflatePipe::open(doc_, st, true);
        if (!reader && (!doc_.decode(st, data, false) || data.empty())) return false;
        MeshBits B{data.data(), data.size(), 0, reader.get(), {}};
        float t0 = 0, t1 = 1;
        if (fn) { t0 = float(dec[4]); t1 = float(dec[5]); }  // the parametric range of the vertex data
        if (fn) { S.useT = 1; fillLut(S, colorOf, t0, t1); }
        using V = MeshV;
        auto readV = [&](V& o) {
            o.x = float(dec[0] + B.get(bpc) * (dec[1] - dec[0]));
            o.y = float(dec[2] + B.get(bpc) * (dec[3] - dec[2]));
            for (int i = 0; i < nc; ++i) o.c[i] = float(dec[4 + 2 * i] + B.get(bpcomp) * (dec[5 + 2 * i] - dec[4 + 2 * i]));
        };
        const size_t maxV = 3u << 21;          // triangle vertices (types 4, 6, 7): 75 MB
        const size_t maxLattice = size_t(1) << 25;  // lattice vertices (type 5): 400 MB with its levels
        auto emit = [&](const V& a) {
            S.tri.push_back(a.x); S.tri.push_back(a.y);
            if (fn) S.triT.push_back(t1 != t0 ? std::clamp((a.c[0] - t0) / (t1 - t0), 0.f, 1.f) : 0.f);
            else S.triC.push_back(colorOf(a.c));
        };
        auto triangle = [&](const V& a, const V& b, const V& cc) {
            if (S.tri.size() / 2 >= maxV) {
                out_.dropped |= kDropMeshSize;
                return;
            }
            emit(a); emit(b); emit(cc);
        };
        int vbits = 2 * bpc + nc * bpcomp;
        if (S.type == 4) {
            // other readers start each vertex on a byte boundary
            V va{}, vb{}, vc{};
            int have = 0;
            while (B.has(bpf + vbits)) {
                int f = int(B.raw(bpf));
                V nv{};
                readV(nv);
                B.align();
                if (have < 3 && f != 0 && have == 0) continue;  // must start with a free vertex
                if (f == 0 || have < 3) {
                    if (f == 0 && have >= 3) have = 0;
                    (have == 0 ? va : have == 1 ? vb : vc) = nv;
                    if (++have == 3) triangle(va, vb, vc);
                    continue;
                }
                if (f == 1) { va = vb; vb = vc; vc = nv; }
                else { vb = vc; vc = nv; }  // f == 2: (va, vc, new)
                triangle(va, vb, vc);
            }
        } else if (S.type == 5) {
            int vpr = inum("VerticesPerRow");
            if (vpr < 2) return false;
            S.lattice.emplace_back();
            Shading::Lattice& L = S.lattice[0];
            L.w = vpr;
            const size_t rowBits = size_t(vpr) * size_t(vbits);
            float bx0 = 1e30f, by0 = 1e30f, bx1 = -1e30f, by1 = -1e30f;
            if (!reader) {  // the row count is known from the data size: no regrowth
                const size_t rows = std::min(data.size() * 8 / rowBits, maxLattice / size_t(vpr));
                L.xy.reserve(rows * size_t(vpr) * 2);
                if (fn) L.t.reserve(rows * size_t(vpr));
                else L.c.reserve(rows * size_t(vpr));
            }
            while (B.has(int(std::min<size_t>(rowBits, size_t(1) << 30)))) {
                if (size_t(L.h + 1) * size_t(vpr) > maxLattice) {
                    out_.dropped |= kDropMeshSize;
                    break;
                }
                for (int i = 0; i < vpr; ++i) {
                    V nv{};
                    readV(nv);
                    L.xy.push_back(nv.x);
                    L.xy.push_back(nv.y);
                    bx0 = std::min(bx0, nv.x); bx1 = std::max(bx1, nv.x);
                    by0 = std::min(by0, nv.y); by1 = std::max(by1, nv.y);
                    if (fn) L.t.push_back(t1 != t0 ? std::clamp((nv.c[0] - t0) / (t1 - t0), 0.f, 1.f) : 0.f);
                    else L.c.push_back(colorOf(nv.c));
                }
                ++L.h;
            }
            if (L.h < 2) {
                S.lattice.clear();
                return true;
            }
            S.latBox[0] = bx0; S.latBox[1] = by0; S.latBox[2] = bx1; S.latBox[3] = by1;
            buildLatticeLevels(S);
        } else {  // 6 Coons, 7 tensor
            const bool tensor = S.type == 7;
            struct P { float x, y; };
            P pt[4][4] = {}, prevP[4][4] = {};
            float col[4][8] = {}, prevC[4][8] = {};  // corners: 0 = p00, 1 = p03, 2 = p33, 3 = p30
            bool havePrev = false;
            // stream order of the 12 boundary points and 4 interior points
            static const int ord[16][2] = {{0, 0}, {0, 1}, {0, 2}, {0, 3}, {1, 3}, {2, 3}, {3, 3}, {3, 2},
                                           {3, 1}, {3, 0}, {2, 0}, {1, 0}, {1, 1}, {1, 2}, {2, 2}, {2, 1}};
            auto readP = [&](P& o) {
                o.x = float(dec[0] + B.get(bpc) * (dec[1] - dec[0]));
                o.y = float(dec[2] + B.get(bpc) * (dec[3] - dec[2]));
            };
            auto readC = [&](float* o) {
                for (int i = 0; i < nc; ++i) o[i] = float(dec[4 + 2 * i] + B.get(bpcomp) * (dec[5 + 2 * i] - dec[4 + 2 * i]));
            };
            while (B.has(bpf)) {
                int f = int(B.raw(bpf));
                int npts = (f == 0 ? 12 : 8) + (tensor ? 4 : 0), ncol = f == 0 ? 4 : 2;
                if (!B.has(npts * 2 * bpc + ncol * nc * bpcomp)) break;
                if (f != 0 && !havePrev) break;
                int first = 0;
                if (f != 0) {
                    // shared edge of the previous patch becomes p00..p03 and the colours c00, c03
                    static const int e[4][4][2] = {{}, {{0, 3}, {1, 3}, {2, 3}, {3, 3}},
                                                   {{3, 3}, {3, 2}, {3, 1}, {3, 0}},
                                                   {{3, 0}, {2, 0}, {1, 0}, {0, 0}}};
                    static const int ec[4][2] = {{0, 0}, {1, 2}, {2, 3}, {3, 0}};
                    if (f > 3) break;
                    for (int k = 0; k < 4; ++k) pt[0][k] = prevP[e[f][k][0]][e[f][k][1]];
                    std::copy(prevC[ec[f][0]], prevC[ec[f][0]] + 8, col[0]);
                    std::copy(prevC[ec[f][1]], prevC[ec[f][1]] + 8, col[1]);
                    first = 4;
                }
                for (int k = first; k < 12; ++k) readP(pt[ord[k][0]][ord[k][1]]);
                if (tensor) for (int k = 12; k < 16; ++k) readP(pt[ord[k][0]][ord[k][1]]);
                for (int k = f == 0 ? 0 : 2; k < 4; ++k) readC(col[k]);
                if (!tensor) {  // Coons: interior points of the equivalent tensor patch
                    auto I = [&](int a0, int a1, int b0, int b1, int c0, int c1, int d0, int d1, int e0, int e1,
                                 int f0, int f1, int g0, int g1, int h0, int h1, int j0, int j1) {
                        P r;
                        r.x = (-4 * pt[a0][a1].x + 6 * (pt[b0][b1].x + pt[c0][c1].x) - 2 * (pt[d0][d1].x + pt[e0][e1].x) +
                               3 * (pt[f0][f1].x + pt[g0][g1].x) - pt[h0][h1].x) / 9;
                        r.y = (-4 * pt[a0][a1].y + 6 * (pt[b0][b1].y + pt[c0][c1].y) - 2 * (pt[d0][d1].y + pt[e0][e1].y) +
                               3 * (pt[f0][f1].y + pt[g0][g1].y) - pt[h0][h1].y) / 9;
                        (void)j0; (void)j1;
                        return r;
                    };
                    pt[1][1] = I(0, 0, 0, 1, 1, 0, 0, 3, 3, 0, 3, 1, 1, 3, 3, 3, 0, 0);
                    pt[1][2] = I(0, 3, 0, 2, 1, 3, 0, 0, 3, 3, 3, 2, 1, 0, 3, 0, 0, 0);
                    pt[2][1] = I(3, 0, 3, 1, 2, 0, 3, 3, 0, 0, 0, 1, 2, 3, 0, 3, 0, 0);
                    pt[2][2] = I(3, 3, 3, 2, 2, 3, 3, 0, 0, 3, 0, 2, 2, 0, 0, 0, 0, 0);
                }
                tessellate(pt, col, nc, emit, S);
                std::copy(&pt[0][0], &pt[0][0] + 16, &prevP[0][0]);
                std::copy(&col[0][0], &col[0][0] + 32, &prevC[0][0]);
                havePrev = true;
                if (S.tri.size() / 2 >= maxV) break;
            }
        }
        return true;
    }

    // Coarser lattice levels: every second row and column, always keeping the last ones (the mesh edge).
    static void buildLatticeLevels(Shading& S) {
        auto pick = [](int n) {
            std::vector<int> v;
            for (int i = 0; i < n; i += 2) v.push_back(i);
            if (v.back() != n - 1) v.push_back(n - 1);
            return v;
        };
        while (S.lattice.back().w > 2 || S.lattice.back().h > 2) {
            const Shading::Lattice& a = S.lattice.back();
            Shading::Lattice b;
            std::vector<int> cols = pick(a.w), rows = pick(a.h);
            b.w = int(cols.size());
            b.h = int(rows.size());
            if (b.w == a.w && b.h == a.h) break;
            b.xy.reserve(size_t(b.w) * size_t(b.h) * 2);
            for (int r : rows)
                for (int c : cols) {
                    size_t k = size_t(r) * size_t(a.w) + size_t(c);
                    b.xy.push_back(a.xy[2 * k]);
                    b.xy.push_back(a.xy[2 * k + 1]);
                    if (!a.c.empty()) b.c.push_back(a.c[k]);
                    if (!a.t.empty()) b.t.push_back(a.t[k]);
                }
            S.lattice.push_back(std::move(b));
        }
    }

    template <class P, class E>
    void tessellate(const P (&pt)[4][4], const float (&col)[4][8], int nc, E& emit, Shading& S) {
        // grid density from the control polygon's extent (DL units after the shading matrix)
        float x0 = 1e30f, y0 = 1e30f, x1 = -1e30f, y1 = -1e30f;
        for (auto& r : pt) for (auto& q : r) { x0 = std::min(x0, q.x); x1 = std::max(x1, q.x); y0 = std::min(y0, q.y); y1 = std::max(y1, q.y); }
        double ext = std::max(x1 - x0, y1 - y0) * S.m.scale();
        int N = std::clamp(int(std::sqrt(std::max(0.0, ext)) * 1.5), 2, 24);
        auto bern = [](float t, float* b) { float u = 1 - t; b[0] = u * u * u; b[1] = 3 * u * u * t; b[2] = 3 * u * t * t; b[3] = t * t * t; };
        using V = MeshV;
        std::vector<V> g(size_t((N + 1) * (N + 1)));
        for (int j = 0; j <= N; ++j)
            for (int i = 0; i <= N; ++i) {
                float u = float(i) / N, v = float(j) / N, bu[4], bv[4];
                bern(u, bu); bern(v, bv);
                V& o = g[size_t(j * (N + 1) + i)];
                o.x = o.y = 0;
                for (int a = 0; a < 4; ++a)
                    for (int b = 0; b < 4; ++b) { o.x += pt[a][b].x * bu[a] * bv[b]; o.y += pt[a][b].y * bu[a] * bv[b]; }
                for (int k = 0; k < nc; ++k)  // bilinear in (u, v): c00 at (0,0), c03 (0,1), c33 (1,1), c30 (1,0)
                    o.c[k] = (1 - u) * (1 - v) * col[0][k] + (1 - u) * v * col[1][k] + u * v * col[2][k] + u * (1 - v) * col[3][k];
            }
        for (int j = 0; j < N; ++j)
            for (int i = 0; i < N; ++i) {
                const V& a = g[size_t(j * (N + 1) + i)];
                const V& b = g[size_t(j * (N + 1) + i + 1)];
                const V& c2 = g[size_t((j + 1) * (N + 1) + i)];
                const V& d2 = g[size_t((j + 1) * (N + 1) + i + 1)];
                emit(a); emit(b); emit(c2);
                emit(b); emit(d2); emit(c2);
            }
    }

    uint32_t colorFromOperands(const CSInfo* cs, double alpha, bool& pattern) {
        pattern = false;
        int nn = 0;
        float fv[32] = {0};
        for (int i = 0; i < nops_ && nn < 32; ++i)
            if (ops_[i].k == 0) fv[nn++] = float(ops_[i].n);
            else if (ops_[i].k == 1) pattern = true;
        if (!cs) cs = &g_gray;
        if (cs->kind == CSKind::Pattern) {
            pattern = true;
            if (cs->alt && nn > 0) return withAlpha(csToRGB(cs->alt.get(), fv), alpha);  // uncoloured pattern colour
            return withAlpha(packRGBA(0.6, 0.6, 0.6, 1), alpha);
        }
        return withAlpha(csToRGB(cs, fv), alpha);
    }

    static uint32_t withAlpha(uint32_t c, double a) { return (c & 0x00ffffff) | (uint32_t(std::clamp(a, 0.0, 1.0) * 255 + 0.5) << 24); }

    // ------------------------------------------------------------- text
    FontInfo* font(const Ctx& c, std::string_view name) {
        const Dict* fd = nullptr;
        if (c.res)
            if (const Obj* f = c.res->get("Font"))
                if (const Dict* fonts = doc_.dictOf(*f))
                    if (const Obj* e = fonts->get(name)) fd = doc_.dictOf(*e);
        if (!fd) {
            problem(kProblemResource);
            return nullptr;
        }
        auto it = fonts_.find(fd);
        if (it != fonts_.end()) return it->second.get();
        auto fi = std::make_unique<FontInfo>();
        const Obj* st = fd->get("Subtype");
        if (st && st->isName("Type0")) {
            fi->cid = true;
            if (const Obj* df = fd->get("DescendantFonts")) {
                Obj arr = doc_.resolve(*df);
                const Dict* d = arr.t == ObjType::Arr && !arr.a->v.empty() ? doc_.dictOf(arr.a->v[0]) : nullptr;
                if (d) {
                    if (const Obj* dw = d->get("DW")) fi->dw = float(doc_.resolve(*dw).num(1000));
                    Obj dw2 = d->get("DW2") ? doc_.resolve(*d->get("DW2")) : Obj();
                    if (dw2.t == ObjType::Arr && dw2.a->v.size() >= 2) {
                        fi->dw2vy = float(doc_.resolve(dw2.a->v[0]).num(880));
                        fi->dw2w1 = float(doc_.resolve(dw2.a->v[1]).num(-1000));
                    }
                    Obj w2 = d->get("W2") ? doc_.resolve(*d->get("W2")) : Obj();
                    if (w2.t == ObjType::Arr) {  // c [w1 vx vy ...]  or  cfirst clast w1 vx vy
                        auto& v = w2.a->v;
                        auto num = [&](size_t i) { return float(doc_.resolve(v[i]).num()); };
                        for (size_t i = 0; i + 1 < v.size() && fi->cidW2.size() < 65536;) {
                            const double c0 = doc_.resolve(v[i]).num(-1);
                            Obj nx = doc_.resolve(v[i + 1]);
                            if (nx.t == ObjType::Arr) {
                                auto& a = nx.a->v;
                                for (size_t k = 0; k + 2 < a.size() && c0 >= 0 && c0 + double(k / 3) <= 65535; k += 3)
                                    fi->cidW2[uint32_t(c0) + uint32_t(k / 3)] = {float(doc_.resolve(a[k]).num()),
                                                                                 float(doc_.resolve(a[k + 1]).num()),
                                                                                 float(doc_.resolve(a[k + 2]).num())};
                                i += 2;
                            } else if (i + 4 < v.size()) {
                                const double c1 = nx.num(-1);
                                const FontInfo::VMetrics m{num(i + 2), num(i + 3), num(i + 4)};
                                if (c0 >= 0 && c1 >= c0 && c1 <= 65535)
                                    for (uint32_t cc = uint32_t(c0); cc <= uint32_t(c1); ++cc) fi->cidW2[cc] = m;
                                i += 5;
                            } else {
                                break;
                            }
                        }
                    }
                    Obj w = d->get("W") ? doc_.resolve(*d->get("W")) : Obj();
                    if (w.t == ObjType::Arr) {
                        auto& v = w.a->v;
                        // CIDs are 0..65535; other values are skipped.
                        auto cidOf = [](double x, uint32_t& out) {
                            if (!(x >= 0 && x <= 65535)) return false;
                            out = uint32_t(x);
                            return true;
                        };
                        for (size_t i = 0; i + 1 < v.size();) {
                            uint32_t c0 = 0;
                            const bool ok0 = cidOf(doc_.resolve(v[i]).num(), c0);
                            Obj nx = doc_.resolve(v[i + 1]);
                            if (nx.t == ObjType::Arr) {
                                for (size_t k = 0; ok0 && k < nx.a->v.size() && c0 + k <= 65535; ++k)
                                    fi->cidW[c0 + uint32_t(k)] = float(doc_.resolve(nx.a->v[k]).num());
                                i += 2;
                            } else if (i + 2 < v.size()) {
                                uint32_t c1 = 0;
                                const bool ok1 = cidOf(nx.num(), c1);
                                float wv = float(doc_.resolve(v[i + 2]).num());
                                if (ok0 && ok1)
                                    for (uint32_t cc = c0; cc <= c1; ++cc) fi->cidW[cc] = wv;
                                i += 3;
                            } else {
                                break;
                            }
                        }
                    }
                }
            }
        } else {
            if (const Obj* fc = fd->get("FirstChar")) fi->firstChar = int(doc_.resolve(*fc).num());
            Obj w = fd->get("Widths") ? doc_.resolve(*fd->get("Widths")) : Obj();
            if (w.t == ObjType::Arr)
                for (auto& e : w.a->v) fi->widths.push_back(float(doc_.resolve(e).num()));
            if (const Obj* desc = fd->get("FontDescriptor"))
                if (const Dict* dd = doc_.dictOf(*desc))
                    if (const Obj* mw = dd->get("MissingWidth")) fi->missing = float(doc_.resolve(*mw).num());
            if (st && st->isName("Type3"))
                if (const Obj* fm = fd->get("FontMatrix")) {
                    Obj m = doc_.resolve(*fm);
                    if (m.t == ObjType::Arr && !m.a->v.empty()) fi->scale = float(doc_.resolve(m.a->v[0]).num(0.001) * 1000);
                }
        }
        if (opt_.fonts) {
            std::shared_ptr<FontProgram> held = opt_.fonts->get(doc_, fd);
            fi->prog = held.get();
            if (fi->prog && fi->prog->embeddedDamaged()) problem(kProblemFont);
            fi->vertical = fi->cid && fi->prog && fi->prog->vertical();
            fi->pageIdx = uint16_t(std::min<size_t>(out_.fonts.size(), 65535));
            out_.fonts.push_back(std::move(held));
        }
        FontInfo* r = fi.get();
        fonts_.emplace(fd, std::move(fi));
        return r;
    }

    void showText(Ctx& c, std::string_view raw, bool hex) {
        if (hex) decodeHex(raw, sbuf_);
        else decodeLiteral(raw, sbuf_);
        GState& g = c.gs;
        DL& dl = out_.dls[c.dl];
        bool cid = g.font && g.font->cid;
        const bool vert = g.font && g.font->vertical;
        FontProgram* prog = g.font ? g.font->prog : nullptr;
        uint32_t g0 = uint32_t(dl.glyphs.size());
        const uint32_t p0 = uint32_t(dl.glyphPos.size());
        dl.glyphPos.push_back(0.f);  // run header: matrix index, set below
        float x0 = FLT_MAX, y0 = FLT_MAX, x1 = -FLT_MAX, y1 = -FLT_MAX;
        Mat base{g.fs * g.th, 0, 0, g.fs, 0, g.ts};
        Mat run = base.mul(c.tm).mul(g.ctm);  // the 2x2 part is constant within the string
        TextSink* text = opt_.text;
        const int tr3 = g.tr & 3;
        const float runSize = text ? float(std::hypot(run.c, run.d)) : 0.f;
        const auto* sb = reinterpret_cast<const uint8_t*>(sbuf_.data());
        const size_t sn = sbuf_.size();
        for (size_t i = 0; i < sn && dl.glyphs.size() - g0 < 65535;) {
            uint32_t code;
            size_t k;
            if (prog) {
                k = prog->nextCode(sb + i, sn - i, code);
            } else if (cid) {
                k = sn - i >= 2 ? 2 : 0;
                code = k ? uint32_t(sb[i]) << 8 | sb[i + 1] : 0;
            } else {
                k = 1;
                code = sb[i];
            }
            if (!k) break;
            i += k;
            uint32_t wkey = cid && prog ? prog->cidFor(code) : code;
            double w0 = (g.font ? g.font->width(wkey) : 500) / 1000.0;
            FontInfo::VMetrics vm{0, 0, 0};
            Mat trm = base.mul(c.tm).mul(g.ctm);
            if (vert) {  // the glyph's vertical origin, at (vx, vy) of its horizontal one, is the current point
                vm = g.font->vmetrics(wkey, float(w0 * 1000.0));
                Mat b2 = base;
                b2.e -= vm.vx / 1000.0 * g.fs * g.th;
                b2.f -= vm.vy / 1000.0 * g.fs;
                trm = b2.mul(c.tm).mul(g.ctm);
            }
            float px = float(trm.e), py = float(trm.f);
            if (text) {
                char32_t u[8];
                int nu = 0;
                if (prog) nu = prog->unicode(code, u, 8);
                else if (code >= 0x20 && code < 0x7f) u[nu++] = char32_t(code);
                const double asc = prog ? prog->ascent() : 0.8, des = prog ? prog->descent() : -0.2;
                const double w = w0 > 0 ? w0 : 0.5;
                const double xs[4] = {0, w, w, 0}, ys[4] = {des, des, asc, asc};
                Quad q;
                for (int j = 0; j < 4; ++j) {
                    q.p[2 * j] = float(trm.a * xs[j] + trm.c * ys[j] + trm.e);
                    q.p[2 * j + 1] = float(trm.b * xs[j] + trm.d * ys[j] + trm.f);
                }
                if (g.font && g.font->textFont < 0)
                    g.font->textFont = text->font(g.font, prog ? prog->name() : std::string(), prog ? prog->style() : 0);
                text->glyph(c.dl, q, runSize, u, nu, tr3 == 3 ? kTextInvisible : 0, c.ocg,
                            g.font ? uint16_t(g.font->textFont) : 0, c.depth == 0 && c.dl == 0 ? c.mcid : -1);
            }
            dl.glyphPos.push_back(px);
            dl.glyphPos.push_back(py);
            dl.glyphs.push_back(prog ? g.font->slot(code, float(w0 * 1000.0)) : uint16_t(code));
            x0 = std::min(x0, px);
            y0 = std::min(y0, py);
            x1 = std::max(x1, px);
            y1 = std::max(y1, py);
            if (vert) {
                const double ty = vm.w1 / 1000.0 * g.fs + g.tc + (k == 1 && code == 32 ? g.tw : 0);
                c.tm = Mat{1, 0, 0, 1, 0, ty}.mul(c.tm);
            } else {
                double tx = (w0 * g.fs + g.tc + (k == 1 && code == 32 ? g.tw : 0)) * g.th;
                c.tm = Mat{1, 0, 0, 1, tx, 0}.mul(c.tm);
            }
        }
        uint32_t n = uint32_t(dl.glyphs.size()) - g0;
        if (!n) {
            dl.glyphPos.resize(p0);
            return;
        }
        // Text on one baseline (the usual case) keeps its y once: [y, x0, x1, ...] instead of n pairs.
        bool oneBaseline = true;
        float* gp = dl.glyphPos.data() + p0 + 1;
        for (uint32_t k = 1; k < n && oneBaseline; ++k) oneBaseline = memcmp(&gp[2 * k + 1], &gp[1], sizeof(float)) == 0;
        if (oneBaseline) {
            const float y = gp[1];
            for (uint32_t k = 0; k < n; ++k) gp[1 + k] = gp[2 * k];  // never overwrites an x not yet moved
            gp[0] = y;
            dl.glyphPos.resize(size_t(p0) + 2 + n);
        }
        float sz = float(std::max(std::hypot(run.a, run.b), std::hypot(run.c, run.d)));
        Paint p = g.paint;
        int tr = g.tr & 7;
        uint8_t fl = 0;
        if (tr == 0 || tr == 2 || tr == 4 || tr == 6) fl |= kFill;
        if (tr == 1 || tr == 2 || tr == 5 || tr == 6) fl |= kStroke;
        p.width = (fl & kStroke) ? g.lineWidthUser * float(g.ctm.scale()) : 0;
        if (!(fl & kFill)) p.fill = 0;
        if (!(fl & kStroke)) p.stroke = 0;
        if (!(fl & kFill) || !g.fillPattern) p.fillShade = 0;
        if (!(fl & kStroke) || !g.strokePattern) p.strokeShade = 0;
        const uint32_t mi = matIndex(c.dl, Mat{run.a, run.b, run.c, run.d, 0, 0});
        memcpy(&dl.glyphPos[p0], &mi, sizeof mi);
        if (oneBaseline) fl |= kOneBaseline;
        uint32_t fi = g.font ? g.font->pageIdx : 0;
        Cmd cmd{Op::Glyphs, fl, c.ocg, paintIndex(p), g0, n | fi << 16, p0, {}};
        dl.setBox(cmd, x0 - sz, y0 - sz, x1 + sz, y1 + sz);
        dl.cmds.push_back(cmd);
        out_.st.glyphs += n;
    }

    // ------------------------------------------------------------- xobjects
    void transformBox(const Mat& m, double x0, double y0, double x1, double y1, float* out) {
        double xs[4] = {x0, x1, x0, x1}, ys[4] = {y0, y0, y1, y1};
        double a = DBL_MAX, b = DBL_MAX, cc = -DBL_MAX, d = -DBL_MAX;
        for (int i = 0; i < 4; ++i) {
            double X = m.a * xs[i] + m.c * ys[i] + m.e, Y = m.b * xs[i] + m.d * ys[i] + m.f;
            a = std::min(a, X);
            b = std::min(b, Y);
            cc = std::max(cc, X);
            d = std::max(d, Y);
        }
        out[0] = float(a);
        out[1] = float(b);
        out[2] = float(cc);
        out[3] = float(d);
    }

    void doXObject(Ctx& c, std::string_view name) {
        const Obj* xo = c.res ? c.res->get("XObject") : nullptr;
        const Dict* xd = xo ? doc_.dictOf(*xo) : nullptr;
        const Obj* e = xd ? xd->get(name) : nullptr;
        Obj so = e ? doc_.resolve(*e) : Obj();
        if (so.t != ObjType::Strm) {
            problem(kProblemResource);
            return;
        }
        uint64_t key = e->t == ObjType::Ref ? e->ref.num : uint64_t(reinterpret_cast<uintptr_t>(e));
        const Dict* sd = so.s->dict;
        const Obj* st = sd->get("Subtype");
        uint16_t xocg = c.ocg;
        if (const Obj* oc = sd->get("OC")) xocg = ocgNest(c.ocg, ocgForEntry(*oc));
        if (st && st->isName("Image")) {
            emitImage(c, so.s, uint32_t(key), xocg);
            out_.st.images++;
            return;
        }
        if (!st || !st->isName("Form")) return;
        formXObject(c, key, so, sd, xocg);
    }

    void emitImage(Ctx& c, const Stream* is, uint32_t key, uint16_t ocg) {
        {
            DL& dl = out_.dls[c.dl];
            uint32_t mi = matIndex(c.dl, c.gs.ctm);
            Cmd cmd{Op::Image, 0, ocg, 0, mi, key, 0, {}};
            if (opt_.images) {
                ImageEntry* ie = opt_.images->get(doc_, is);
                if (ie->w <= 0 || ie->h <= 0) problem(kProblemImage);
                cmd.b = uint32_t(out_.images.size());
                out_.images.push_back(ie);
                if (ie->stencil) {
                    cmd.flags |= kStencil;
                    Paint p = c.gs.paint;
                    p.stroke = 0; p.width = 0;
                    cmd.paint = paintIndex(p);
                } else {
                    Paint p{};
                    p.fill = withAlpha(0xffffffu, c.gs.fillAlpha);  // carries the fill alpha (ca)
                    p.blend = c.gs.paint.blend;
                    cmd.paint = paintIndex(p);
                }
            }
            { float tb[4]; transformBox(c.gs.ctm, 0, 0, 1, 1, tb); dl.setBox(cmd, tb); }
            dl.cmds.push_back(cmd);
        }
    }

    void formXObject(Ctx& c, uint64_t key, const Obj& so, const Dict* sd, uint16_t xocg) {
        if (c.depth > 24) {
            out_.dropped |= kDropFormDepth;
            return;
        }
        if (std::find(activeForms_.begin(), activeForms_.end(), key) != activeForms_.end()) return;  // a cycle
        out_.st.forms++;
        Mat fm;
        if (const Obj* m = sd->get("Matrix")) {
            Obj a = doc_.resolve(*m);
            if (a.t == ObjType::Arr && a.a->v.size() >= 6) {
                double v[6];
                for (int i = 0; i < 6; ++i) v[i] = doc_.resolve(a.a->v[size_t(i)]).num();
                fm = {v[0], v[1], v[2], v[3], v[4], v[5]};
            }
        }
        double bb[4] = {-1e9, -1e9, 1e9, 1e9};
        bool hasBB = false;
        if (const Obj* b = sd->get("BBox")) {
            Obj a = doc_.resolve(*b);
            if (a.t == ObjType::Arr && a.a->v.size() >= 4) {
                for (int i = 0; i < 4; ++i) bb[i] = doc_.resolve(a.a->v[size_t(i)]).num();
                hasBB = true;
            }
        }
        const Dict* fres = c.res;
        if (const Obj* r = sd->get("Resources"))
            if (const Dict* rd = doc_.dictOf(*r)) fres = rd;
        bool group = false;
        GroupInfo gi;
        if (const Dict* gd = sd->get("Group") ? doc_.dictOf(*sd->get("Group")) : nullptr) {
            const Obj* s = gd->get("S");
            group = s && doc_.resolve(*s).isName("Transparency");
            if (group) {
                gi.alpha = float(std::clamp(c.gs.fillAlpha, 0.0, 1.0));
                gi.blend = c.gs.paint.blend;
                if (const Obj* i = gd->get("I")) gi.isolated = doc_.resolve(*i).t == ObjType::Bool && doc_.resolve(*i).b;
                if (const Obj* k = gd->get("K")) gi.knockout = doc_.resolve(*k).t == ObjType::Bool && doc_.resolve(*k).b;
            }
        }
        // A group composites as a whole with the alpha and blend mode in effect at the Do; inside it they
        // start at 1 / Normal (11.6.6). Inlined forms keep the per-object approximation.
        GState inner = c.gs;
        if (group && opt_.instanceForms) {
            inner.fillAlpha = inner.strokeAlpha = 1;
            inner.paint.fill = withAlpha(inner.paint.fill, 1);
            inner.paint.stroke = withAlpha(inner.paint.stroke, 1);
            inner.paint.blend = kBlendNormal;
        }

        activeForms_.push_back(key);
        if (opt_.instanceForms) {
            const Paint& gp = inner.paint;
            auto ck = std::make_tuple(key, gp.fill, gp.stroke, c.gs.lineWidthUser);
            uint32_t sub;
            auto it = formCache_.find(ck);
            if (it != formCache_.end()) {
                sub = it->second;
            } else {
                sub = uint32_t(out_.dls.size());
                out_.dls.emplace_back();
                if (hasBB) {
                    float tb[4];
                    transformBox(fm, bb[0], bb[1], bb[2], bb[3], tb);
                    double m = 0.05 * std::max(tb[2] - tb[0], tb[3] - tb[1]);
                    out_.dls[sub].setFrame(tb[0] - m, tb[1] - m, tb[2] + m, tb[3] + m);
                }
                GState g0 = inner;
                g0.ctm = fm;
                g0.clipDepth = 0;
                g0.clipLevel = 0;
                g0.smaskDepth = 0;
                g0.ocgBase = 0;  // the Instance command carries the enclosing group
                runForm(so.s, fres, sub, g0, c.depth + 1, hasBB ? bb : nullptr, fm);
                formCache_.emplace(ck, sub);
            }
            DL& dl = out_.dls[c.dl];
            uint32_t mi = matIndex(c.dl, c.gs.ctm);
            uint32_t gidx = 0;
            if (group) {
                out_.groups.push_back(gi);
                gidx = uint32_t(out_.groups.size());
            }
            if (opt_.text) opt_.text->instance(c.dl, sub, c.gs.ctm, xocg, c.depth == 0 && c.dl == 0 ? c.mcid : -1);
            Cmd cmd{Op::Instance, uint8_t(group ? kGroup : 0), xocg, gidx, mi, sub, 0, {}};
            { float tb[4]; transformBox(fm.mul(c.gs.ctm), bb[0], bb[1], bb[2], bb[3], tb); dl.setBox(cmd, tb); }
            dl.cmds.push_back(cmd);
            out_.st.instances++;
        } else {
            GState g0 = c.gs;
            g0.ctm = fm.mul(c.gs.ctm);
            g0.clipDepth = c.gs.clipDepth;
            g0.clipLevel = c.gs.clipDepth;
            g0.ocgBase = xocg;
            int before = c.gs.clipDepth;
            runForm(so.s, fres, c.dl, g0, c.depth + 1, hasBB ? bb : nullptr, g0.ctm);
            (void)before;
        }
        activeForms_.pop_back();
    }

    void runForm(const Stream* s, const Dict* res, uint32_t dl, const GState& g0, int depth, const double* bb,
                 const Mat& bbm, bool uncolored = false) {
        std::vector<uint8_t> buf;
        auto t0 = std::chrono::steady_clock::now();
        bool damaged = false;
        doc_.decode(s, buf, true, &damaged);
        if (damaged) problem(kProblemStreamData);
        out_.st.decodeMs += std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
        out_.st.contentBytes += buf.size();
        GState g = g0;
        int baseDepth = g.clipDepth;
        if (bb) {  // clip to BBox
            DL& d = out_.dls[dl];
            uint32_t v0 = uint32_t(d.verbs.size()), p0 = uint32_t(d.pts.size() / 2);
            double xs[4] = {bb[0], bb[2], bb[2], bb[0]}, ys[4] = {bb[1], bb[1], bb[3], bb[3]};
            for (int i = 0; i < 4; ++i) {
                d.verbs.push_back(uint8_t(i == 0 ? Verb::Move : Verb::Line));
                d.pts.push_back(float(bbm.a * xs[i] + bbm.c * ys[i] + bbm.e));
                d.pts.push_back(float(bbm.b * xs[i] + bbm.d * ys[i] + bbm.f));
            }
            d.verbs.push_back(uint8_t(Verb::Close));
            Cmd cmd{Op::ClipPush, 0, 0, 0, v0, 5, p0, {}};
            { float tb[4]; transformBox(bbm, bb[0], bb[1], bb[2], bb[3], tb); d.setBox(cmd, tb); }
            d.cmds.push_back(cmd);
            g.clipDepth++;
        }
        run(buf.data(), buf.size(), res, dl, g, depth, baseDepth, uncolored);
    }

    // An "EI" keyword after p (inline image end), as a whole word.
    LAMINA_NOINLINE static bool hasEI(const uint8_t* p, const uint8_t* end) {
        for (const uint8_t* q = p; q + 2 <= end; ++q)
            if (q[0] == 'E' && q[1] == 'I' && isWs(q[-1]) && (q + 2 == end || !isRegular(q[2]))) return true;
        return false;
    }

    void inlineImage(Ctx& c, const uint8_t*& p, const uint8_t* end) {
        flushSegments();
        Parser ps{p, end, &tmp_};
        const uint8_t* dictBeg = p;
        const uint8_t* dictEnd = p;
        int64_t w = 0, h = 0, bpc = 8, comps = 1;
        bool filtered = false, mask = false;
        for (;;) {
            ps.skipWs();
            if (ps.p >= end) break;
            if (ps.p + 2 <= end && ps.p[0] == 'I' && ps.p[1] == 'D' && (ps.p + 2 == end || !isRegular(ps.p[2]))) {
                dictEnd = ps.p;
                ps.p += 2;
                break;
            }
            Obj k = ps.parse();
            if (k.t != ObjType::Name) {
                if (ps.p < end && k.isNull()) ++ps.p;
                continue;
            }
            Obj v = ps.parse();
            std::string_view kn = k.str();
            if (kn == "W" || kn == "Width") w = int64_t(v.num());
            else if (kn == "H" || kn == "Height") h = int64_t(v.num());
            else if (kn == "BPC" || kn == "BitsPerComponent") bpc = int64_t(v.num(8));
            else if (kn == "F" || kn == "Filter") filtered = !v.isNull();
            else if (kn == "IM" || kn == "ImageMask") mask = v.t == ObjType::Bool && v.b;
            else if (kn == "CS" || kn == "ColorSpace") {
                std::string_view cn = v.str();
                comps = (cn == "RGB" || cn == "DeviceRGB") ? 3 : (cn == "CMYK" || cn == "DeviceCMYK") ? 4 : 1;
            }
        }
        const uint8_t* q = ps.p;
        if (q < end && isWs(*q)) ++q;
        if (mask) {
            comps = 1;
            bpc = 1;
        }
        const uint8_t* stop = nullptr;
        if (!filtered && w > 0 && h > 0) {
            size_t len = size_t(h) * size_t((w * comps * bpc + 7) / 8);
            const uint8_t* e = q + len;
            Parser chk{e, end, &tmp_};
            if (e <= end && chk.keyword("EI")) stop = chk.p;
        }
        const uint8_t* dataEnd = stop ? stop - 2 : nullptr;
        if (!stop) {
            // "EI" preceded by white space, followed by a delimiter, and then by text that looks like content
            // (binary filter output can contain " EI " by chance).
            auto looksLikeContent = [&](const uint8_t* t) {
                for (int i = 0; i < 24 && t < end; ++i, ++t) {
                    if (t + 2 < end && t[0] == 'I' && t[1] == 'D' && isWs(t[2])) return true;  // next inline image
                    if (!(isWs(*t) || (*t >= 0x20 && *t < 0x7f))) return false;
                }
                return true;
            };
            for (const uint8_t* s = q; s + 2 <= end; ++s)
                if (s[0] == 'E' && s[1] == 'I' && (s == q || isWs(s[-1])) && (s + 2 == end || !isRegular(s[2])) &&
                    looksLikeContent(s + 2)) {
                    stop = s + 2;
                    dataEnd = s;
                    break;
                }
        }
        p = stop ? stop : end;
        if (!dataEnd) dataEnd = end;
        if (dataEnd < q) dataEnd = q;
        const Stream* is = doc_.internInline(dictBeg, dictEnd, q, size_t(dataEnd - q), c.res);
        emitImage(c, is, uint32_t(reinterpret_cast<uintptr_t>(is)), c.ocg);
        out_.st.inlineImages++;
    }

    // The MCID of a BDC property list (inline or named in /Properties), or -1.
    int32_t mcidFor(const Ctx& c, const Operand& props) {
        const Dict* d = nullptr;
        Obj o;
        if (props.k == 1 && c.res) {
            if (const Obj* pr = c.res->get("Properties"))
                if (const Dict* pd = doc_.dictOf(*pr))
                    if (const Obj* e = pd->get(props.s)) d = doc_.dictOf(*e);
        } else if (props.k == 5) {
            d = doc_.dictOf(props.obj);
        }
        const Obj* m = d ? d->get("MCID") : nullptr;
        if (!m) return -1;
        o = doc_.resolve(*m);
        return o.isNum() && o.num() >= 0 && o.num() < 2147483647.0 ? int32_t(o.num()) : -1;
    }

    void setMcid(Ctx& c, int32_t id) {
        if (id == c.mcid) return;
        c.mcid = id;
        if (c.depth != 0 || c.dl != 0) return;  // ids inside forms are not the page's
        const uint32_t at = uint32_t(out_.dls[0].cmds.size());
        auto& r = out_.mcidRuns;
        if (!r.empty() && r.back().first == at) r.back().second = id;
        else if (r.size() < (1u << 24)) r.emplace_back(at, id);
    }

    uint16_t ocgFor(const Ctx& c, const Operand& props) {
        Obj o;
        uint64_t num = 0;
        if (props.k == 1 && c.res) {
            if (const Obj* pr = c.res->get("Properties"))
                if (const Dict* pd = doc_.dictOf(*pr))
                    if (const Obj* e = pd->get(props.s)) {
                        if (e->t == ObjType::Ref) num = e->ref.num;
                        o = doc_.resolve(*e);
                    }
        } else if (props.k == 5) {
            o = props.obj;
        }
        return ocgForRef(num, o);
    }

    // Combines the enclosing group with a nested one: the content is visible only when both are.
    uint16_t ocgNest(uint16_t outer, uint16_t inner) {
        if (!inner || inner == outer) return outer;
        if (!outer) return inner;
        const uint32_t key = uint32_t(outer) << 16 | inner;
        auto it = ocgPair_.find(key);
        if (it != ocgPair_.end()) return it->second;
        if (out_.ocgTerms.size() >= 65535) return out_.ocgHidden[outer - 1] ? outer : inner;  // out of indices
        std::vector<PageDL::OcTerm> terms = out_.ocgTerms[outer - 1];
        terms.insert(terms.end(), out_.ocgTerms[inner - 1].begin(), out_.ocgTerms[inner - 1].end());
        out_.ocgTerms.push_back(std::move(terms));
        out_.ocgNames.push_back(out_.ocgNames[inner - 1]);
        out_.ocgHidden.push_back(out_.ocgHidden[outer - 1] || out_.ocgHidden[inner - 1]);
        const uint16_t idx = uint16_t(out_.ocgTerms.size());
        ocgPair_.emplace(key, idx);
        return idx;
    }

    uint16_t ocgForEntry(const Obj& e) {
        if (e.t != ObjType::Ref) return 0;
        return ocgForRef(e.ref.num, doc_.resolve(e));
    }

    uint16_t ocgForRef(uint64_t num, const Obj& o) {
        if (!num) return 0;
        auto it = ocgIdx_.find(uint32_t(num));
        if (it != ocgIdx_.end()) return it->second;
        if (out_.ocgTerms.size() >= 65535) return 0;  // out of indices: shown
        uint16_t idx = uint16_t(out_.ocgNames.size() + 1);
        std::string nm;
        bool hid = doc_.ocgHidden(uint32_t(num), opt_.intent);
        PageDL::OcTerm term;
        term.groups.push_back(uint32_t(num));
        if (o.t == ObjType::Dct) {
            if (const Obj* n = o.d->get("Name")) {
                Obj nv = doc_.resolve(*n);
                if (nv.t == ObjType::Str) decodeLiteral(nv.str(), nm);
            }
            if (const Obj* ty = o.d->get("Type"); ty && doc_.resolve(*ty).isName("OCMD")) {
                // Membership dictionary: /P AnyOn (default), AllOn, AnyOff, AllOff over /OCGs.
                std::vector<bool> st;
                term.groups.clear();
                if (const Obj* g = o.d->get("OCGs")) {
                    Obj gv = doc_.resolve(*g);
                    if (gv.t == ObjType::Ref) {
                        st.push_back(!doc_.ocgHidden(gv.ref.num, opt_.intent));
                        term.groups.push_back(gv.ref.num);
                    } else if (gv.t == ObjType::Arr) {
                        for (const Obj& e : gv.a->v)
                            if (e.t == ObjType::Ref) {
                                st.push_back(!doc_.ocgHidden(e.ref.num, opt_.intent));
                                term.groups.push_back(e.ref.num);
                            }
                    }
                }
                std::string_view pol = "AnyOn";
                if (const Obj* pp = o.d->get("P")) { Obj pv = doc_.resolve(*pp); if (pv.t == ObjType::Name) pol = pv.str(); }
                term.policy = pol == "AllOn"    ? PageDL::OcTerm::AllOn
                              : pol == "AnyOff" ? PageDL::OcTerm::AnyOff
                              : pol == "AllOff" ? PageDL::OcTerm::AllOff
                                                : PageDL::OcTerm::AnyOn;
                bool any = false, all = true;
                for (bool v : st) { any |= v; all &= v; }
                bool vis = st.empty() ? true
                         : pol == "AllOn" ? all : pol == "AnyOff" ? !all : pol == "AllOff" ? !any : any;
                hid = !vis;
            }
        }
        out_.ocgNames.push_back(nm);
        out_.ocgHidden.push_back(hid);
        out_.ocgTerms.push_back({std::move(term)});
        ocgIdx_.emplace(uint32_t(num), idx);
        return idx;
    }

    // ------------------------------------------------------------- main loop
    // The lexer over one window of contents. kWindow: the window may be followed by more of the same stream
    // (ContentChain::partial), and a token cut by its end is read again from its start once more is in. Without
    // it, the loop does no bookkeeping at all (a separate instance keeps the common case as fast as it can be).
    template <bool kWindow>
    void lex(Ctx& c, const uint8_t* p, const uint8_t* end, ContentChain* chain) {
        // start of the token being read and the operands before it
        const uint8_t* tok = p;
        int tokN = nops_;
        size_t tokA = arr_.size();
        bool win = kWindow;
        if (cancelled_) return;
        for (;;) {
            if (p >= end) {
                if (!kWindow || !win) break;
                p = tok;
                nops_ = tokN;
                arr_.resize(tokA);
                const auto w = chain->refill(tok, p, end, size_t(end - p) + ContentChain::kPiece,
                                             nops_ > 0 || !arr_.empty());
                tok = w.from, p = w.p, end = w.end;
                win = chain->partial();
                continue;
            }
            uint8_t ch = *p;
            if (isWs(ch)) {
                ++p;
                continue;
            }
            if (kWindow && win) {
                tok = p;
                tokN = nops_;
                tokA = arr_.size();
            }
            if (unsigned(ch - '0') < 10 || ch == '-' || ch == '+' || ch == '.') {
                bool isInt;
                int64_t iv;
                double v = parseNumber(p, end, isInt, iv);
                if (nops_ < 64) {
                    ops_[nops_].k = 0;
                    ops_[nops_].s = {};
                    ops_[nops_].n = v;
                    ++nops_;
                }
                continue;
            }
            switch (ch) {
                case '/': {
                    const uint8_t* s = ++p;
                    while (p < end && isRegular(*p)) ++p;
                    if (nops_ < 64) {
                        ops_[nops_].k = 1;
                        ops_[nops_].s = {reinterpret_cast<const char*>(s), size_t(p - s)};
                        ++nops_;
                    }
                    continue;
                }
                case '(': {
                    const uint8_t* s = ++p;
                    int d = 1;
                    while (p < end) {
                        if (*p == '\\') {
                            p += 2;
                            continue;
                        }
                        if (*p == '(') ++d;
                        else if (*p == ')' && --d == 0) break;
                        ++p;
                    }
                    if (nops_ < 64) {
                        ops_[nops_].k = 2;
                        ops_[nops_].s = {reinterpret_cast<const char*>(s), size_t(std::min(p, end) - s)};
                        ++nops_;
                    }
                    if (p < end) ++p;
                    continue;
                }
                case '<': {
                    if (p + 1 < end && p[1] == '<') {
                        Parser ps{p, end, &tmp_};
                        Obj o = ps.parse();
                        p = ps.p;
                        if (nops_ < 64) {
                            ops_[nops_].k = 5;
                            ops_[nops_].s = {};
                            ops_[nops_].obj = o;
                            ++nops_;
                        }
                        continue;
                    }
                    const uint8_t* s = ++p;
                    while (p < end && *p != '>') ++p;
                    if (nops_ < 64) {
                        ops_[nops_].k = 3;
                        ops_[nops_].s = {reinterpret_cast<const char*>(s), size_t(p - s)};
                        ++nops_;
                    }
                    if (p < end) ++p;
                    continue;
                }
                case '[': {
                    ++p;
                    uint32_t a0 = uint32_t(arr_.size());
                    while (p < end && *p != ']') {
                        uint8_t e = *p;
                        if (isWs(e)) {
                            ++p;
                        } else if (unsigned(e - '0') < 10 || e == '-' || e == '+' || e == '.') {
                            bool isInt;
                            int64_t iv;
                            Operand o{};
                            o.k = 0;
                            o.n = parseNumber(p, end, isInt, iv);
                            arr_.push_back(o);
                        } else if (e == '(') {
                            const uint8_t* s = ++p;
                            int d = 1;
                            while (p < end) {
                                if (*p == '\\') {
                                    p += 2;
                                    continue;
                                }
                                if (*p == '(') ++d;
                                else if (*p == ')' && --d == 0) break;
                                ++p;
                            }
                            Operand o{};
                            o.k = 2;
                            o.s = {reinterpret_cast<const char*>(s), size_t(std::min(p, end) - s)};
                            arr_.push_back(o);
                            if (p < end) ++p;
                        } else if (e == '<') {
                            const uint8_t* s = ++p;
                            while (p < end && *p != '>') ++p;
                            Operand o{};
                            o.k = 3;
                            o.s = {reinterpret_cast<const char*>(s), size_t(p - s)};
                            arr_.push_back(o);
                            if (p < end) ++p;
                        } else if (e == '/') {
                            const uint8_t* s = ++p;
                            while (p < end && isRegular(*p)) ++p;
                            Operand o{};
                            o.k = 1;
                            o.s = {reinterpret_cast<const char*>(s), size_t(p - s)};
                            arr_.push_back(o);
                        } else if (e == '%') {  // a comment, up to the end of the line
                            while (p < end && *p != '\n' && *p != '\r') ++p;
                        } else {
                            ++p;  // nested arrays/junk ignored
                        }
                    }
                    if (p < end) ++p;
                    if (nops_ < 64) {
                        ops_[nops_].k = 4;
                        ops_[nops_].s = {};
                        ops_[nops_].a0 = a0;
                        ops_[nops_].an = uint32_t(arr_.size()) - a0;
                        ++nops_;
                    }
                    continue;
                }
                case '%':
                    while (p < end && *p != '\n' && *p != '\r') ++p;
                    continue;
                case ']':
                case '>':
                case '{':
                case '}':
                case ')':
                    ++p;
                    problem(kProblemSyntax);
                    continue;
                default:
                    break;
            }
            const uint8_t* s = p;
            while (p < end && isRegular(*p)) ++p;
            if (kWindow && win && p >= end) continue;  // the operator may go on: read it again
            size_t len = size_t(p - s);
            if (len == 0) {
                ++p;
                continue;
            }
            if (len <= 3) {
                uint32_t k = 0;
                for (size_t i = 0; i < len; ++i) k |= uint32_t(s[i]) << (8 * i);
                if (k == K("BI")) {
                    flushSegments();  // the image paints after the pending segment run
                    // the whole inline image (up to EI) must be in the window
                    while (kWindow && win && !hasEI(p, end)) {
                        const auto w = chain->refill(tok, p, end, size_t(end - p) * 2 + ContentChain::kPiece, true);
                        tok = w.from, p = w.p, end = w.end;
                        win = chain->partial();
                    }
                    inlineImage(c, p, end);
                } else if (!g_lexOnly) {
                    exec(c, k);
                }
                if (opt_.cancel && (++cancelTick_ & 1023) == 0 && opt_.cancel->load(std::memory_order_relaxed)) {
                    cancelled_ = true;
                    return;
                }
            } else {
                longToken(std::string_view(reinterpret_cast<const char*>(s), len));
            }
            nops_ = 0;
            arr_.clear();
            if (kWindow && win) {
                tok = p;
                tokN = 0;
                tokA = 0;
                // nothing read from the window is pending now: move it on before reaching its end
                if (size_t(end - p) < ContentChain::kMargin) {
                    const auto w = chain->refill(tok, p, end, ContentChain::kPiece, false);
                    tok = w.from, p = w.p, end = w.end;
                    win = chain->partial();
                }
            }
        }
    }

    void run(const uint8_t* p, size_t n, const Dict* res, uint32_t dl, const GState& g0, int depth, int baseClip = 0,
             bool uncolored = false, ContentChain* chain = nullptr) {
        Ctx c;
        c.uncolored = uncolored;
        c.dl = dl;
        c.res = res;
        c.gs = g0;
        c.baseCtm = g0.ctm;
        c.ocg = g0.ocgBase;
        c.depth = depth;
        const uint8_t* end = p + n;
        // Nested runs (forms, patterns, soft masks) may start while the caller is still reading its
        // operands, e.g. a TJ array whose glyphs are filled with a tiling pattern: keep them intact.
        struct OperandScope {
            Interp& in;
            int n;
            Operand saved[64];
            std::vector<Operand> arr;
            explicit OperandScope(Interp& i) : in(i), n(i.nops_) {
                std::copy(i.ops_, i.ops_ + n, saved);
                arr.swap(i.arr_);
            }
            ~OperandScope() {
                std::copy(saved, saved + n, in.ops_);
                in.nops_ = n;
                in.arr_.swap(arr);
            }
        } scope(*this);
        nops_ = 0;
        arr_.clear();
        for (;;) {
            if (chain && chain->partial()) lex<true>(c, p, end, chain);
            else lex<false>(c, p, end, chain);
            // Page contents in several streams: the next one, read when this one ends (operands may carry over).
            {
                const uint8_t* np = nullptr;
                size_t nn = 0;
                if (!chain || !chain->next(np, nn, nops_ > 0 || !arr_.empty())) break;
                p = np;
                end = np + nn;
            }
        }
        flushSegments();
        if ((nops_ > 0 || !arr_.empty()) && !cancelled_) problem(kProblemSyntax);  // operands without an operator
        // unwind
        while (!c.stack.empty()) {
            int d = c.stack.back().clipDepth;
            popClips(c, d);
            c.gs = c.stack.back();
            c.stack.pop_back();
        }
        popClips(c, baseClip);
    }

    // Inlined into the lexer loops: one call per operator otherwise shows on slower cores.
    LAMINA_ALWAYS_INLINE void exec(Ctx& c, uint32_t k) {
        out_.st.ops++;
        // Painting order: the pending segment run goes before anything that is not its own path ops.
        if (k != K("m") && k != K("l") && k != K("S")) flushSegments();
        GState& g = c.gs;
        if (c.uncolored)
            switch (k) {
                case K("CS"): case K("cs"): case K("SC"): case K("SCN"): case K("sc"): case K("scn"):
                case K("G"): case K("g"): case K("RG"): case K("rg"): case K("K"): case K("k"): return;
                default: break;
            }
        switch (k) {
            // ---- path construction
            case K("m"):
                c.cx = c.sx = num(0);
                c.cy = c.sy = num(1);
                c.verbs.push_back(uint8_t(Verb::Move));
                addPt(c, c.cx, c.cy);
                break;
            case K("l"):
                if (c.verbs.empty()) {
                    c.verbs.push_back(uint8_t(Verb::Move));
                    addPt(c, num(0), num(1));
                }
                c.cx = num(0);
                c.cy = num(1);
                c.verbs.push_back(uint8_t(Verb::Line));
                addPt(c, c.cx, c.cy);
                break;
            case K("c"):
                c.verbs.push_back(uint8_t(Verb::Cubic));
                addPt(c, num(0), num(1));
                addPt(c, num(2), num(3));
                c.cx = num(4);
                c.cy = num(5);
                addPt(c, c.cx, c.cy);
                break;
            case K("v"):
                c.verbs.push_back(uint8_t(Verb::Cubic));
                addPt(c, c.cx, c.cy);
                addPt(c, num(0), num(1));
                c.cx = num(2);
                c.cy = num(3);
                addPt(c, c.cx, c.cy);
                break;
            case K("y"):
                c.verbs.push_back(uint8_t(Verb::Cubic));
                addPt(c, num(0), num(1));
                c.cx = num(2);
                c.cy = num(3);
                addPt(c, c.cx, c.cy);
                addPt(c, c.cx, c.cy);
                break;
            case K("h"):
                if (!c.verbs.empty()) {
                    c.verbs.push_back(uint8_t(Verb::Close));
                    c.cx = c.sx;
                    c.cy = c.sy;
                }
                break;
            case K("re"): {
                double x = num(0), y = num(1), w = num(2), h = num(3);
                c.verbs.push_back(uint8_t(Verb::Move));
                addPt(c, x, y);
                c.verbs.push_back(uint8_t(Verb::Line));
                addPt(c, x + w, y);
                c.verbs.push_back(uint8_t(Verb::Line));
                addPt(c, x + w, y + h);
                c.verbs.push_back(uint8_t(Verb::Line));
                addPt(c, x, y + h);
                c.verbs.push_back(uint8_t(Verb::Close));
                c.cx = c.sx = x;
                c.cy = c.sy = y;
                break;
            }
            // ---- painting
            case K("S"): emitPath(c, kStroke); break;
            case K("s"):
                if (!c.verbs.empty()) c.verbs.push_back(uint8_t(Verb::Close));
                emitPath(c, kStroke);
                break;
            case K("f"):
            case K("F"): emitPath(c, kFill); break;
            case K("f*"): emitPath(c, kFill | kEvenOdd); break;
            case K("B"): emitPath(c, kFill | kStroke); break;
            case K("B*"): emitPath(c, kFill | kEvenOdd | kStroke); break;
            case K("b"):
                if (!c.verbs.empty()) c.verbs.push_back(uint8_t(Verb::Close));
                emitPath(c, kFill | kStroke);
                break;
            case K("b*"):
                if (!c.verbs.empty()) c.verbs.push_back(uint8_t(Verb::Close));
                emitPath(c, kFill | kEvenOdd | kStroke);
                break;
            case K("n"): emitPath(c, 0); break;
            case K("W"):
                c.clipPending = true;
                c.clipEO = false;
                break;
            case K("W*"):
                c.clipPending = true;
                c.clipEO = true;
                break;
            // ---- state
            case K("q"):
                out_.st.qOps++;
                if (c.stack.size() < 256) {
                    c.stack.push_back(g);
                    g.clipLevel = g.clipDepth;
                }
                break;
            case K("Q"):
                if (!c.stack.empty()) {
                    popClips(c, c.stack.back().clipDepth);
                    c.gs = c.stack.back();
                    c.stack.pop_back();
                }
                break;
            case K("cm"): {
                Mat m{num(0), num(1), num(2), num(3), num(4), num(5)};
                g.ctm = m.mul(g.ctm);
                break;
            }
            case K("w"): g.lineWidthUser = float(num(0)); break;
            case K("J"): g.paint.cap = small(num(0), 2); break;
            case K("j"): g.paint.join = small(num(0), 2); break;
            case K("d"): {
                std::vector<float> arr;
                if (nops_ > 0 && ops_[0].k == 4)
                    for (uint32_t i = 0; i < ops_[0].an && i < 64; ++i)
                        if (arr_[ops_[0].a0 + i].k == 0) arr.push_back(float(arr_[ops_[0].a0 + i].n));
                setDash(g, arr, float(num(1)));
                break;
            }
            case K("M"): g.paint.miter = std::max(1.f, float(num(0))); break;
            case K("ri"):
            case K("i"): break;
            case K("gs"): extGState(c, nops_ > 0 ? ops_[0].s : std::string_view()); break;
            // ---- color
            case K("CS"):
                g.strokeCS = colorSpace(c, nops_ > 0 ? ops_[0].s : "DeviceGray");
                g.paint.stroke = withAlpha(initialColor(g.strokeCS), g.strokeAlpha);
                g.strokePattern = g.strokeCS->kind == CSKind::Pattern;
                g.paint.strokeShade = 0;
                break;
            case K("cs"):
                g.fillCS = colorSpace(c, nops_ > 0 ? ops_[0].s : "DeviceGray");
                g.paint.fill = withAlpha(initialColor(g.fillCS), g.fillAlpha);
                g.fillPattern = g.fillCS->kind == CSKind::Pattern;
                g.paint.fillShade = 0;
                break;
            case K("SC"):
            case K("SCN"): {
                bool pat;
                g.paint.stroke = colorFromOperands(g.strokeCS, g.strokeAlpha, pat);
                g.strokePattern = pat;
                g.paint.strokeShade = pat ? patternShade(c, false) : 0;
                break;
            }
            case K("sc"):
            case K("scn"): {
                bool pat;
                g.paint.fill = colorFromOperands(g.fillCS, g.fillAlpha, pat);
                g.fillPattern = pat;
                g.paint.fillShade = pat ? patternShade(c) : 0;
                break;
            }
            case K("G"):
                g.strokePattern = false;
                g.strokeCS = &g_gray;
                g.paint.stroke = packRGBA(num(0), num(0), num(0), g.strokeAlpha);
                break;
            case K("g"):
                g.fillCS = &g_gray;
                g.fillPattern = false;
                g.paint.fill = packRGBA(num(0), num(0), num(0), g.fillAlpha);
                break;
            case K("RG"):
                g.strokePattern = false;
                g.strokeCS = &g_rgb;
                g.paint.stroke = packRGBA(num(0), num(1), num(2), g.strokeAlpha);
                break;
            case K("rg"):
                g.fillCS = &g_rgb;
                g.fillPattern = false;
                g.paint.fill = packRGBA(num(0), num(1), num(2), g.fillAlpha);
                break;
            case K("K"): {
                bool pat;
                g.strokePattern = false;
                g.strokeCS = &g_cmyk;
                g.paint.stroke = colorFromOperands(&g_cmyk, g.strokeAlpha, pat);
                break;
            }
            case K("k"): {
                bool pat;
                g.fillCS = &g_cmyk;
                g.fillPattern = false;
                g.paint.fill = colorFromOperands(&g_cmyk, g.fillAlpha, pat);
                break;
            }
            // ---- text
            case K("BT"):
                c.inText = true;
                c.tm = c.tlm = Mat();
                break;
            case K("ET"): c.inText = false; break;
            case K("Tc"): g.tc = float(num(0)); break;
            case K("Tw"): g.tw = float(num(0)); break;
            case K("Tz"): g.th = float(num(0) / 100.0); break;
            case K("TL"): g.tl = float(num(0)); break;
            case K("Ts"): g.ts = float(num(0)); break;
            case K("Tr"): g.tr = int(num(0)); break;
            case K("Tf"):
                if (nops_ >= 2) {
                    g.font = font(c, ops_[0].s);
                    g.fs = float(ops_[1].n);
                }
                break;
            case K("Td"):
                c.tlm = Mat{1, 0, 0, 1, num(0), num(1)}.mul(c.tlm);
                c.tm = c.tlm;
                break;
            case K("TD"):
                g.tl = float(-num(1));
                c.tlm = Mat{1, 0, 0, 1, num(0), num(1)}.mul(c.tlm);
                c.tm = c.tlm;
                break;
            case K("Tm"):
                c.tm = c.tlm = Mat{num(0), num(1), num(2), num(3), num(4), num(5)};
                break;
            case K("T*"):
                c.tlm = Mat{1, 0, 0, 1, 0, -g.tl}.mul(c.tlm);
                c.tm = c.tlm;
                break;
            case K("Tj"):
                if (nops_ > 0 && (ops_[0].k == 2 || ops_[0].k == 3)) showText(c, ops_[0].s, ops_[0].k == 3);
                break;
            case K("'"):
                c.tlm = Mat{1, 0, 0, 1, 0, -g.tl}.mul(c.tlm);
                c.tm = c.tlm;
                if (nops_ > 0 && (ops_[nops_ - 1].k == 2 || ops_[nops_ - 1].k == 3))
                    showText(c, ops_[nops_ - 1].s, ops_[nops_ - 1].k == 3);
                break;
            case K("\""):
                if (nops_ >= 3 && (ops_[2].k == 2 || ops_[2].k == 3)) {
                    g.tw = float(ops_[0].n);
                    g.tc = float(ops_[1].n);
                    c.tlm = Mat{1, 0, 0, 1, 0, -g.tl}.mul(c.tlm);
                    c.tm = c.tlm;
                    showText(c, ops_[2].s, ops_[2].k == 3);
                }
                break;
            case K("TJ"):
                if (nops_ > 0 && ops_[0].k == 4) {
                    uint32_t a0 = ops_[0].a0, an = ops_[0].an;
                    for (uint32_t i = 0; i < an; ++i) {
                        const Operand& e = arr_[a0 + i];
                        if (e.k == 0 && g.font && g.font->vertical) {
                            c.tm = Mat{1, 0, 0, 1, 0, -e.n / 1000.0 * g.fs}.mul(c.tm);
                        } else if (e.k == 0) {
                            double tx = -e.n / 1000.0 * g.fs * g.th;
                            c.tm = Mat{1, 0, 0, 1, tx, 0}.mul(c.tm);
                        } else if (e.k == 2 || e.k == 3) {
                            std::string_view sv = e.s;
                            showText(c, sv, e.k == 3);
                        }
                    }
                }
                break;
            // ---- xobjects, shading
            case K("Do"):
                if (nops_ > 0 && ops_[0].k == 1) doXObject(c, ops_[0].s);
                break;
            case K("sh"): {
                if (nops_ < 1 || ops_[0].k != 1) break;
                const Obj* so = c.res ? c.res->get("Shading") : nullptr;
                const Dict* sd = so ? doc_.dictOf(*so) : nullptr;
                const Obj* e = sd ? sd->get(ops_[0].s) : nullptr;
                if (!e) {
                    problem(kProblemResource);
                    break;
                }
                uint16_t si = shadingRef(c, *e, g.ctm, false);
                if (!si) break;
                DL& dl = out_.dls[c.dl];
                uint32_t mi = matIndex(c.dl, g.ctm);
                Paint p{};
                p.fill = withAlpha(0xffffffu, g.fillAlpha);
                p.blend = g.paint.blend;
                p.fillShade = si;
                Cmd cmd{Op::Shading, kFill, c.ocg, paintIndex(p), mi, uint32_t(si - 1), 0, {-32768, -32768, 32767, 32767}};
                if (const Shading& S = out_.shadings[si - 1]; S.hasBBox) {
                    float tb[4];
                    transformBox(g.ctm, S.bbox[0], S.bbox[1], S.bbox[2], S.bbox[3], tb);
                    dl.setBox(cmd, tb);
                }
                dl.cmds.push_back(cmd);
                out_.st.shadings++;
                break;
            }
            // ---- marked content
            case K("BMC"):
                c.mc.push_back(0);
                c.mcids.push_back(-1);
                break;
            case K("BDC"): {
                uint16_t o = 0;
                if (nops_ >= 2 && ops_[0].k == 1 && ops_[0].s == "OC") o = ocgFor(c, ops_[1]);
                c.mc.push_back(o);
                c.ocg = ocgNest(c.ocg, o);
                const int32_t id = nops_ >= 2 ? mcidFor(c, ops_[1]) : -1;
                c.mcids.push_back(id);
                if (id >= 0) setMcid(c, id);
                break;
            }
            case K("EMC"): {
                if (!c.mc.empty()) c.mc.pop_back();
                c.ocg = c.gs.ocgBase;
                for (uint16_t m : c.mc) c.ocg = ocgNest(c.ocg, m);
                if (!c.mcids.empty()) {
                    c.mcids.pop_back();
                    int32_t id = -1;
                    for (int32_t v : c.mcids)
                        if (v >= 0) id = v;
                    setMcid(c, id);
                }
                break;
            }
            default: otherOperator(k); break;
        }
    }

    uint8_t blendMode(const Obj& v) {
        static const char* names[] = {"Normal", "Multiply", "Screen", "Overlay", "Darken", "Lighten", "ColorDodge",
                                      "ColorBurn", "HardLight", "SoftLight", "Difference", "Exclusion", "Hue",
                                      "Saturation", "Color", "Luminosity"};
        auto one = [&](const Obj& n) -> int {
            if (n.t != ObjType::Name) return -1;
            if (n.str() == "Compatible") return 0;
            for (int i = 0; i < 16; ++i)
                if (n.str() == names[i]) return i;
            return -1;
        };
        if (v.t == ObjType::Arr) {  // first recognised entry
            for (const Obj& e : v.a->v)
                if (int m = one(doc_.resolve(e)); m >= 0) return uint8_t(m);
            return 0;
        }
        return uint8_t(std::max(0, one(v)));
    }

    // ExtGState /SMask: /None ends the active soft mask; a mask dictionary renders its group into a
    // sub-DL and pushes a soft-mask clip, popped by Q like any clip (11.6.5.2).
    void softMask(Ctx& c, const Obj& v) {
        GState& g = c.gs;
        auto endActive = [&] {
            if (g.smaskDepth > 0 && g.smaskDepth == g.clipDepth) popClips(c, g.clipDepth - 1);
            g.smaskDepth = 0;
        };
        if (v.t == ObjType::Name) { endActive(); return; }
        if (v.t != ObjType::Dct) return;
        const Dict* md = v.d;
        const Obj* go = md->get("G");
        if (!go) return;
        uint64_t key = go->t == ObjType::Ref ? go->ref.num : 0;
        Obj gs = doc_.resolve(*go);
        if (gs.t != ObjType::Strm) return;
        if (c.depth > 20) {
            out_.dropped |= kDropMaskDepth;
            return;
        }
        if (key && std::find(activeForms_.begin(), activeForms_.end(), key) != activeForms_.end()) return;
        endActive();
        const Dict* gd = gs.s->dict;
        SoftMask sm;
        const Obj* so = md->get("S");
        sm.luminosity = !(so && doc_.resolve(*so).isName("Alpha"));
        // BC is in the mask group's colour space (/Group /CS); without one it cannot be read (black is
        // kept, as other readers do). DeviceN/ICC spaces: taken by component count.
        size_t groupComps = 0;
        if (const Dict* grd = gd->get("Group") ? doc_.dictOf(*gd->get("Group")) : nullptr)
            if (const Obj* cso = grd->get("CS")) {
                Obj csv = doc_.resolve(*cso);
                if (csv.isName("DeviceGray") || csv.isName("CalGray")) groupComps = 1;
                else if (csv.isName("DeviceRGB") || csv.isName("CalRGB")) groupComps = 3;
                else if (csv.isName("DeviceCMYK")) groupComps = 4;
                else if (csv.t == ObjType::Arr) groupComps = 99;  // by count
            }
        if (const Obj* bc = md->get("BC"); bc && groupComps) {
            Obj a = doc_.resolve(*bc);
            if (a.t == ObjType::Arr && (groupComps == 99 || a.a->v.size() == groupComps)) {
                double x[4] = {0, 0, 0, 0};
                size_t n = std::min<size_t>(4, a.a->v.size());
                for (size_t i = 0; i < n; ++i) x[i] = doc_.resolve(a.a->v[i]).num();
                if (n == 1) sm.backdrop = packRGBA(x[0], x[0], x[0], 1);
                else if (n == 3) sm.backdrop = packRGBA(x[0], x[1], x[2], 1);
                else if (n == 4) sm.backdrop = packRGBA((1 - x[0]) * (1 - x[3]), (1 - x[1]) * (1 - x[3]), (1 - x[2]) * (1 - x[3]), 1);
            }
        }
        if (const Obj* tr = md->get("TR")) {
            if (auto fn = PdfFunction::parse(doc_, *tr); fn && fn->nIn == 1 && fn->nOut >= 1) {
                sm.transfer.resize(256);
                float out[16];
                for (int i = 0; i < 256; ++i) {
                    float x = i / 255.f;
                    fn->eval(&x, out);
                    sm.transfer[size_t(i)] = uint8_t(std::clamp(out[0], 0.f, 1.f) * 255.f + 0.5f);
                }
            }
        }
        double m6[6] = {1, 0, 0, 1, 0, 0}, bb[4];
        bool hasBB = numArray(gd->get("BBox"), bb, 4);
        numArray(gd->get("Matrix"), m6, 6);
        Mat fm{m6[0], m6[1], m6[2], m6[3], m6[4], m6[5]};
        Mat full = fm.mul(g.ctm);  // mask group space -> this DL's space (the CTM when the gs is set)
        const Dict* fres = c.res;
        if (const Obj* r = gd->get("Resources"))
            if (const Dict* rd = doc_.dictOf(*r)) fres = rd;
        uint32_t sub = uint32_t(out_.dls.size());
        out_.dls.emplace_back();
        {   // same box frame as the host DL: the mask is drawn in its coordinates
            const DL& host = out_.dls[c.dl];
            DL& m = out_.dls[sub];
            m.fcx = host.fcx; m.fcy = host.fcy; m.fs = host.fs;
        }
        GState g0;
        g0.ctm = full;
        g0.fillCS = g0.strokeCS = &g_gray;
        if (key) activeForms_.push_back(key);
        runForm(gs.s, fres, sub, g0, c.depth + 1, hasBB ? bb : nullptr, full);
        if (key) activeForms_.pop_back();
        sm.dl = sub;
        bool blackBackdrop = (sm.backdrop & 0xffffffu) == 0;
        out_.softMasks.push_back(std::move(sm));
        DL& dl = out_.dls[c.dl];
        Cmd cmd{Op::ClipPush, kSoftMask, c.ocg, uint32_t(out_.softMasks.size() - 1), uint32_t(dl.verbs.size()), 0,
                uint32_t(dl.pts.size() / 2), {-32768, -32768, 32767, 32767}};
        if (hasBB && (!sm.luminosity || blackBackdrop)) {  // the mask is zero outside the group's BBox
            float tb[4];
            transformBox(full, std::min(bb[0], bb[2]), std::min(bb[1], bb[3]), std::max(bb[0], bb[2]), std::max(bb[1], bb[3]), tb);
            dl.setBox(cmd, tb);
        }
        dl.cmds.push_back(cmd);
        g.clipDepth++;
        g.smaskDepth = g.clipDepth;
        out_.st.clips++;
    }

    void extGState(Ctx& c, std::string_view name) {
        const Obj* eg = c.res ? c.res->get("ExtGState") : nullptr;
        const Dict* egd = eg ? doc_.dictOf(*eg) : nullptr;
        const Dict* d = egd && egd->get(name) ? doc_.dictOf(*egd->get(name)) : nullptr;
        if (!d) {
            problem(kProblemResource);
            return;
        }
        GState& g = c.gs;
        for (auto& [k, v0] : d->v) {
            Obj v = doc_.resolve(v0);
            if (k == "LW") g.lineWidthUser = float(v.num(1));
            else if (k == "LC") g.paint.cap = small(v.num(), 2);
            else if (k == "LJ") g.paint.join = small(v.num(), 2);
            else if (k == "ML") g.paint.miter = std::max(1.f, float(v.num(10)));
            else if (k == "CA") {
                g.strokeAlpha = v.num(1);
                g.paint.stroke = withAlpha(g.paint.stroke, g.strokeAlpha);
            } else if (k == "ca") {
                g.fillAlpha = v.num(1);
                g.paint.fill = withAlpha(g.paint.fill, g.fillAlpha);
            } else if (k == "BM") {
                g.paint.blend = blendMode(v);
            } else if (k == "SMask") {
                softMask(c, v);
            } else if (k == "D" && v.t == ObjType::Arr && v.a->v.size() >= 2) {
                Obj da = doc_.resolve(v.a->v[0]);
                std::vector<float> arr;
                if (da.t == ObjType::Arr)
                    for (size_t i = 0; i < da.a->v.size() && i < 64; ++i) arr.push_back(float(doc_.resolve(da.a->v[i]).num()));
                setDash(g, arr, float(doc_.resolve(v.a->v[1]).num()));
            }
        }
    }
};

}  // namespace

bool interpretPage(Document& doc, const Page& page, PageDL& out, const InterpOptions& opt) {
    memcpy(out.box, page.box, sizeof(out.box));
    bool cancelled;
    {
        Interp in(doc, out, opt);
        in.runPage(page);
        cancelled = in.cancelled() || (opt.cancel && opt.cancel->load(std::memory_order_relaxed));
    }
    if (cancelled) return false;
    if (opt.compact) compactDL(out);
    return true;
}

}  // namespace lamina
