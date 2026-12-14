-- Prove2me | Theorems.hex_98.hex_32.Thm_ChachaPolyCt_minv_callocOk_v3
-- name    : ChachaPolyCt.minv_callocOk_v3
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-14T19:33:11.223329+00:00
-- url     : https://prove2.me/theorems/983252e0-8f88-5274-ba2f-2948ed8dfcf2
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — calloc as a constant-time call over MInv_v3
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's calloc in the driver meets the `calloc` contract of `HeapOk_v2` for the concrete representation `MInv_v3` (bundle `Def_ChachaPolyCt_MInv_v3`).
--
--   **Statement.** For every kernel `k` with `KernelOk k`, `HeapCallocOk (kernelProgram k) MInv_v3`: for every environment `env`, a `CtCall` whose precondition is `HeapCallPre MInv_v3 env p` (the representation holds, the caller's secret memory lies in live blocks or `env.others`, `x0` and `x30` are public, and the stack clauses hold) with the clause's own argument and credit conditions. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces, and at the return agree outside `heapSecOut` (the caller's secrets, the caller-saved registers except `x0`, and the stack below the entry `sp`); each run satisfies `HeapCallPost` and the clause's postcondition. The call at `callocAddr` with `x0 = req`, a public `x1 = req2`, both below 2^64, `1 ≤ req * req2 ≤ R` and the product's costs within the credits returns a `FreshBlock` of `req * req2` bytes, all zero, and `MInv_v3` holds again with the block appended and each credit reduced by the product's cost.
--
--   With `ChachaPolyCt.minv_init_v3`, `ChachaPolyCt.minv_frame_v3` and its five siblings, it gives each `ChachaPolyCt.heapReach_<call>Ok_v2`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's calloc(req, req2) as a constant-time call over the representation MInv_v3 (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3

open ChachaPolyCt

theorem ChachaPolyCt.minv_callocOk_v3 :
    ∀ k, KernelOk k → HeapCallocOk (kernelProgram k) MInv_v3 := by
  sorry
