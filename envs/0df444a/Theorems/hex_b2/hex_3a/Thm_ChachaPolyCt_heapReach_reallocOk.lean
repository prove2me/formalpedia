-- Prove2me | Theorems.hex_b2.hex_3a.Thm_ChachaPolyCt_heapReach_reallocOk
-- name    : ChachaPolyCt.heapReach_reallocOk
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-13T16:49:04.244418+00:00
-- url     : https://prove2.me/theorems/b23abb94-aee7-57b1-ae27-d687231c39f9
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, M1 step — realloc(ptr, req) over the allocator's reachable states
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's `realloc` of a live block, in the driver, meets `HeapOk`'s `realloc` contract when the representation is the allocator's reachable states.
--
--   **Statement.** For every kernel `k` with `KernelOk k`, `HeapReallocOk (kernelProgram k) (HeapReach (kernelProgram k))`: this is the `realloc` field of `HeapOk` with `Inv := HeapReach (kernelProgram k)`. For every environment `env`, the call at `reallocAddr` is a `CtCall`. Its precondition is `HeapCallPre`, together with `x0 = e.1` for the live block `e` at index `idx` of the live list, which holds no secret byte. It also asks a public `x1 = req`, `1 ≤ req ≤ R`, and the request's costs within the credits, with four extra mapping credits. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces. At the return they agree outside `heapSecOut`. Each run satisfies `HeapCallPost` with the old block as both extra footprint and released block. The returned `x0` is a `FreshBlock` of `req` bytes apart from the other live blocks, holding the old block's first `min e.2 req` bytes. The representation holds again with the old block removed, the new one appended, the request's costs charged and the old block's refunded.
--
--   M1 follows from this statement and its five siblings `ChachaPolyCt.heapReach_mallocOk`, `…_callocOk`, `…_realloc_nullOk`, `…_free_nullOk`, `…_freeOk`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's realloc(ptr, req) as a constant-time call over the allocator's reachable states (a step of the proof of ChachaPolyCt.exists_heapOk)

import Definitions.hex_ca.hex_c2.Def_ChachaPolyCt_HeapReach

open ChachaPolyCt

theorem ChachaPolyCt.heapReach_reallocOk :
    ∀ k, KernelOk k → HeapReallocOk (kernelProgram k) (HeapReach (kernelProgram k)) := by
  sorry
