-- Prove2me | Theorems.hex_9f.hex_92.Thm_ChachaPolyCt_heapReach_freeOk_v2
-- name    : ChachaPolyCt.heapReach_freeOk_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T02:24:07.639817+00:00
-- url     : https://prove2.me/theorems/9f92762e-7af7-5b00-88a1-5f0809db0511
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, M1 step — free(ptr) over the allocator's reachable states
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's `free` of a live block, in the driver, meets `HeapOk_v2`'s `free` contract when the representation is the allocator's reachable states.
--
--   **Statement.** For every kernel `k` with `KernelOk k`, `HeapFreeOk (kernelProgram k) (HeapReach_v2 (kernelProgram k))`: this is the `free` field of `HeapOk_v2` with `Inv := HeapReach_v2 (kernelProgram k)`. For every environment `env`, the call at `freeAddr` is a `CtCall`. Its precondition is `HeapCallPre` together with `x0 = e.1` for the live block `e` at index `idx` of the live list, which holds no secret byte. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces. At the return they agree outside `heapSecOut`. Each run satisfies `HeapCallPost` with the block as both extra footprint and released block. The representation holds again with the block removed from the live list and its physical, mapping and byte costs refunded.
--
--   M1 follows from this statement and its five siblings `ChachaPolyCt.heapReach_mallocOk_v2`, `…_callocOk`, `…_realloc_nullOk`, `…_reallocOk`, `…_free_nullOk`.
--
--   It replaces `ChachaPolyCt.heapReach_freeOk` (2937b068). The allocator contract that statement states (bundle `ChachaPolyCt_Heap`) admits an `auxv` vector and `AT_RANDOM` seed in the executable's writable image memory, which other code may rewrite between allocator calls, so the first allocation can fault and no representation meets `HeapOk` (`ChachaPolyCt.exists_heapOk` is disproved). The second form uses `HeapEnvOk_v2` (bundle `ChachaPolyCt_Heap_v2`), which keeps the vector and the seed off the image; `HeapReach_v2` starts from it.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's free(ptr) as a constant-time call over the allocator's reachable states (a step of the proof of ChachaPolyCt.exists_heapOk) (second form of the allocator environment, HeapEnvOk_v2)

import Definitions.hex_bb.hex_23.Def_ChachaPolyCt_HeapReach_v2

open ChachaPolyCt

theorem ChachaPolyCt.heapReach_freeOk_v2 :
    ∀ k, KernelOk k → HeapFreeOk (kernelProgram k) (HeapReach_v2 (kernelProgram k)) := by
  sorry
