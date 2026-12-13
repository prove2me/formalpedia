-- Prove2me | Theorems.hex_be.hex_54.Thm_ChachaPolyCt_heapReach_callocOk
-- name    : ChachaPolyCt.heapReach_callocOk
-- status  : Disproved
-- author  : @dbenbenn
-- created : 2026-12-13T16:49:04.354623+00:00
-- url     : https://prove2.me/theorems/be54c3bb-543b-5ba2-a60c-bbfb0fe9b080
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, M1 step — calloc over the allocator's reachable states
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's `calloc` in the driver meets `HeapOk`'s `calloc` contract when the representation is the allocator's reachable states.
--
--   **Statement.** For every kernel `k` with `KernelOk k`, `HeapCallocOk (kernelProgram k) (HeapReach (kernelProgram k))`: this is the `calloc` field of `HeapOk` with `Inv := HeapReach (kernelProgram k)`. For every environment `env`, the call at `callocAddr` is a `CtCall`. Its precondition is `HeapCallPre`, together with `x0 = req` and a public `x1 = req2`, both below 2^64, and `1 ≤ req * req2 ≤ R` with the product's physical, mapping and byte costs within the credits. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces. At the return they agree outside `heapSecOut`. Each run satisfies `HeapCallPost` with no extra footprint, and the returned `x0` is a `FreshBlock` of `req * req2` bytes, all zero. The representation holds again with the block appended and each credit reduced by the product's cost.
--
--   M1 follows from this statement and its five siblings `ChachaPolyCt.heapReach_mallocOk`, `…_realloc_nullOk`, `…_reallocOk`, `…_free_nullOk`, `…_freeOk`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's calloc(req, req2) as a constant-time call over the allocator's reachable states (a step of the proof of ChachaPolyCt.exists_heapOk)

import Definitions.hex_ca.hex_c2.Def_ChachaPolyCt_HeapReach

open ChachaPolyCt

theorem ChachaPolyCt.heapReach_callocOk :
    ∀ k, KernelOk k → HeapCallocOk (kernelProgram k) (HeapReach (kernelProgram k)) := by
  sorry
