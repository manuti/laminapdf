// SPDX-FileCopyrightText: 2026 SECURE CODE METADYNAMICS SL
// SPDX-License-Identifier: MIT
// A Flate stream inflated on a helper thread while its reader uses what came before.
#pragma once
#include <atomic>
#include <condition_variable>
#include <cstdint>
#include <cstring>
#include <deque>
#include <memory>
#include <mutex>
#include <thread>
#include <vector>

#include "io/byte_source.h"
#include "syntax/document.h"
#include "syntax/filters.h"

namespace lamina {

// A Flate stream inflated on a helper thread, a few pieces ahead of the reader (decoding overlaps its use).
class InflatePipe {
public:
    static constexpr size_t kPiece = size_t(1) << 20;
    // 'data' must stay valid until the pipe is destroyed; 'own' (decrypted data) is kept here for that.
    // 'parallel': a large stream may be inflated on several threads (for readers that keep up with that);
    // 'threads': 0 lets flateParallel pick (min(cores, 16)); negative is not passed.
    // 'source', when 'data' lies in it, then gets back the memory of what has been read.
    InflatePipe(const uint8_t* data, size_t len, std::vector<uint8_t> own = {}, bool parallel = false,
                const ByteSource* source = nullptr, int threads = 0)
        : own_(std::move(own)) {
        if (!own_.empty()) data = own_.data(), len = own_.size(), source = nullptr;
        total_ = len;
        th_ = std::thread([this, data, len, parallel, threads, source] {
            size_t released = 0;
            auto consumed = [this, &released, data, source](size_t k) {
                consumed_.store(k, std::memory_order_relaxed);
                if (!source || k <= released) return;
                source->release(data + released, k - released);
                released = k;
            };
            auto push = [this](std::vector<uint8_t>&& v) {
                std::unique_lock<std::mutex> lk(mu_);
                cv_.wait(lk, [this] { return stop_ || ready_.size() < 2; });
                if (stop_) return false;
                ready_.push_back(std::move(v));
                cv_.notify_all();
                return true;
            };
            // The explicit piece size bypasses flateParallel's 32 MiB auto gate: the contents reader
            // calls with streams from 4 MiB on and knows the interpreter keeps up with the pieces.
            if (!parallel || !flateParallel(data, len, push, kPiece, threads, consumed))
                flateChunks(
                    data, len, kPiece,
                    [&push](const uint8_t* b, size_t n) { return push(std::vector<uint8_t>(b, b + n)); },
                    consumed);
            std::lock_guard<std::mutex> lk(mu_);
            done_ = true;
            cv_.notify_all();
        });
    }
    ~InflatePipe() {
        {
            std::lock_guard<std::mutex> lk(mu_);
            stop_ = true;
            cv_.notify_all();
        }
        th_.join();
    }
    InflatePipe(const InflatePipe&) = delete;
    InflatePipe& operator=(const InflatePipe&) = delete;
    // Compressed bytes of the stream the inflater has read so far (monotonic; at most total()).
    size_t consumed() const { return consumed_.load(std::memory_order_relaxed); }
    size_t total() const { return total_; }
    // Up to 'cap' bytes; 0 at the end of the stream.
    size_t read(uint8_t* out, size_t cap) {
        size_t got = 0;
        while (got < cap) {
            if (off_ == cur_.size()) {
                std::unique_lock<std::mutex> lk(mu_);
                cv_.wait(lk, [this] { return !ready_.empty() || done_; });
                if (ready_.empty()) break;
                cur_ = std::move(ready_.front());
                ready_.pop_front();
                off_ = 0;
                cv_.notify_all();
            }
            const size_t k = std::min(cap - got, cur_.size() - off_);
            memcpy(out + got, cur_.data() + off_, k);
            got += k;
            off_ += k;
        }
        return got;
    }
    // Opens a pipe over 's' when it is a plain Flate stream (else null).
    static std::unique_ptr<InflatePipe> open(Document& doc, const Stream* s, bool parallel = false,
                                             int threads = 0) {
        std::vector<uint8_t> dec;
        const uint8_t* data = nullptr;
        size_t len = 0;
        if (!doc.flateSource(s, dec, data, len)) return nullptr;
        return std::make_unique<InflatePipe>(data, len, std::move(dec), parallel,
                                             parallel ? &doc.source() : nullptr, threads);
    }

private:
    std::vector<uint8_t> own_;
    std::atomic<size_t> consumed_{0};
    size_t total_ = 0;
    std::mutex mu_;
    std::condition_variable cv_;
    std::deque<std::vector<uint8_t>> ready_;
    std::vector<uint8_t> cur_;
    size_t off_ = 0;
    bool done_ = false, stop_ = false;
    std::thread th_;
};

}  // namespace lamina
