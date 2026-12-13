-- Prove2me | Theorems.hex_c8.hex_b2.Thm_ChachaPolyCt_heapReach_free_nullOk
-- name    : ChachaPolyCt.heapReach_free_nullOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T16:49:04.647847+00:00
-- url     : https://prove2.me/theorems/c8b2e7d3-2713-5c93-9bbd-e1bad896c940
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, M1 step — free(NULL) over the allocator's reachable states
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's `free` with a null pointer, in the driver, meets `HeapOk`'s `free_null` contract when the representation is the allocator's reachable states.
--
--   **Statement.** For every kernel `k` with `KernelOk k`, `HeapFreeNullOk (kernelProgram k) (HeapReach (kernelProgram k))`: this is the `free_null` field of `HeapOk` with `Inv := HeapReach (kernelProgram k)`. For every environment `env`, the call at `freeAddr` is a `CtCall`. Its precondition is `HeapCallPre` together with `x0 = 0`. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces. At the return they agree outside `heapSecOut`. Each run satisfies `HeapCallPost` with no extra footprint, and the representation holds again with the same indices.
--
--   M1 follows from this statement and its five siblings `ChachaPolyCt.heapReach_mallocOk`, `…_callocOk`, `…_realloc_nullOk`, `…_reallocOk`, `…_freeOk`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's free(NULL) as a constant-time call over the allocator's reachable states (a step of the proof of ChachaPolyCt.exists_heapOk)

import Definitions.hex_ca.hex_c2.Def_ChachaPolyCt_HeapReach

open ChachaPolyCt

theorem ChachaPolyCt.heapReach_free_nullOk :
    ∀ k, KernelOk k → HeapFreeNullOk (kernelProgram k) (HeapReach (kernelProgram k)) := by
  sorry
