-- Prove2me | Theorems.hex_69.hex_73.Thm_ChachaPolyCt_minv_mallocOk_v4
-- name    : ChachaPolyCt.minv_mallocOk_v4
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T02:28:05.430918+00:00
-- url     : https://prove2.me/theorems/697363ea-1294-5150-b7aa-883d59aadc65
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — malloc as a constant-time call over MInv_v4
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's malloc in the driver meets the `malloc` contract of `HeapOk_v2` for the concrete representation `MInv_v4` (bundle `Def_ChachaPolyCt_MInv_v4`).
--
--   **Statement.** For every kernel `k` with `KernelOk k`, `HeapMallocOk (kernelProgram k) MInv_v4`: for every environment `env`, a `CtCall` whose precondition is `HeapCallPre MInv_v4 env p` (the representation holds, the caller's secret memory lies in live blocks or `env.others`, `x0` and `x30` are public, and the stack clauses hold) with the clause's own argument and credit conditions. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces, and at the return agree outside `heapSecOut` (the caller's secrets, the caller-saved registers except `x0`, and the stack below the entry `sp`); each run satisfies `HeapCallPost` and the clause's postcondition. The call at `mallocAddr` with `x0 = req`, `1 ≤ req ≤ R` and the request's physical, mapping and byte costs within the credits returns a `FreshBlock` of `req` bytes, and `MInv_v4` holds again with the block appended and each credit reduced by the request's cost.
--
--   With `ChachaPolyCt.minv_init_v4`, `ChachaPolyCt.minv_frame_v4` and its five siblings, it gives each `ChachaPolyCt.heapReach_<call>Ok_v2`.
--
--   Fourth edition of `ChachaPolyCt.minv_mallocOk_v3`: the representation `MInv_v4` (bundle `Def_ChachaPolyCt_MInv_v4`) adds `AvailNotLazy`. Without it the allocating statements over `MInv_v3` can fail: a `meta_area` page not yet carved may be marked lazily freed, and such a page is not writable.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's malloc(req) as a constant-time call over the representation MInv_v4 (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4

open ChachaPolyCt

theorem ChachaPolyCt.minv_mallocOk_v4 :
    ∀ k, KernelOk k → HeapMallocOk (kernelProgram k) MInv_v4 := by
  sorry
