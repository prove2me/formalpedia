-- Prove2me | Theorems.hex_ac.hex_17.Thm_ChachaPolyCt_minv_mallocOk_v3
-- name    : ChachaPolyCt.minv_mallocOk_v3
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-14T19:33:11.045033+00:00
-- url     : https://prove2.me/theorems/ac171018-4675-5906-8347-85f3a946f8cb
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — malloc as a constant-time call over MInv_v3
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's malloc in the driver meets the `malloc` contract of `HeapOk_v2` for the concrete representation `MInv_v3` (bundle `Def_ChachaPolyCt_MInv_v3`).
--
--   **Statement.** For every kernel `k` with `KernelOk k`, `HeapMallocOk (kernelProgram k) MInv_v3`: for every environment `env`, a `CtCall` whose precondition is `HeapCallPre MInv_v3 env p` (the representation holds, the caller's secret memory lies in live blocks or `env.others`, `x0` and `x30` are public, and the stack clauses hold) with the clause's own argument and credit conditions. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces, and at the return agree outside `heapSecOut` (the caller's secrets, the caller-saved registers except `x0`, and the stack below the entry `sp`); each run satisfies `HeapCallPost` and the clause's postcondition. The call at `mallocAddr` with `x0 = req`, `1 ≤ req ≤ R` and the request's physical, mapping and byte costs within the credits returns a `FreshBlock` of `req` bytes, and `MInv_v3` holds again with the block appended and each credit reduced by the request's cost.
--
--   With `ChachaPolyCt.minv_init_v3`, `ChachaPolyCt.minv_frame_v3` and its five siblings, it gives each `ChachaPolyCt.heapReach_<call>Ok_v2`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's malloc(req) as a constant-time call over the representation MInv_v3 (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3

open ChachaPolyCt

theorem ChachaPolyCt.minv_mallocOk_v3 :
    ∀ k, KernelOk k → HeapMallocOk (kernelProgram k) MInv_v3 := by
  sorry
