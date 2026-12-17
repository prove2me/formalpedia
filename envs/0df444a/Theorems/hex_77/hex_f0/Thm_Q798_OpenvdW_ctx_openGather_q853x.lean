-- Prove2me | Theorems.hex_77.hex_f0.Thm_Q798_OpenvdW_ctx_openGather_q853x
-- name    : Q798.OpenvdW.ctx_openGather_q853x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T17:15:14.512147+00:00
-- url     : https://prove2.me/theorems/77f0077f-a094-5f57-bfd7-975148540ab6
-- title:
--   Q798.OpenvdW.ctx_openGather_q853x (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q798.OpenvdW`, with `open Arm64 ChachaPolyCt`, `open Q789 Q789.SealErr Q791.Ctx Q798.Sealv`):
--
--   ```lean
--   theorem ctx_openGather_q853x {k : State → State} (hk : KernelOk k)
--       {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
--       {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
--       (hH : HeapOk_v2 (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
--       (hO : GlueOpenOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k)) :
--       ∀ env, CtCallOut (kernelProgram k) ctxOpenGatherAddr
--       (fun p s => ApiPre HInv EInv env p (gatherShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
--         ∃ c, CtxHolds Q791.Ctx.CInv env p c s ∧
--           gatherOk c (bufBytes s.mem p.nonce) (bufBytes s.mem p.ad) (bufBytes s.mem p.inp)
--             (bufBytes s.mem p.tag) = p.ok)
--       (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (gatherShape p) (fun _ => False) s₀)
--       (fun p w s₀ s => ApiPost HInv EInv env p (gatherShape p) [] w s₀ s ∧ CtxKept Q791.Ctx.CInv env p s₀ s ∧
--         ObjKept p.q s₀ s ∧
--         retInt s = boolInt p.ok)
--   ```
--
--   **Definitions.** The statement is written with `Q791.Ctx.CInv` (definitions bundle `Q853X000` of this split).
--
--   **Used by.** The proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_c0.hex_8d.Def_Q853X000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.OpenvdW

open Q789 Q789.SealErr Q791.Ctx Q798.Sealv

theorem ctx_openGather_q853x {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    (hO : GlueOpenOk (kernelProgram k) HInv EInv) (hM : MemOk (kernelProgram k)) :
    ∀ env, CtCallOut (kernelProgram k) ctxOpenGatherAddr
    (fun p s => ApiPre HInv EInv env p (gatherShape p) s ∧ ObjOk p ∧ p.zeroed = false ∧
      ∃ c, CtxHolds Q791.Ctx.CInv env p c s ∧
        gatherOk c (bufBytes s.mem p.nonce) (bufBytes s.mem p.ad) (bufBytes s.mem p.inp)
          (bufBytes s.mem p.tag) = p.ok)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (gatherShape p) (fun _ => False) s₀)
    (fun p w s₀ s => ApiPost HInv EInv env p (gatherShape p) [] w s₀ s ∧ CtxKept Q791.Ctx.CInv env p s₀ s ∧
      ObjKept p.q s₀ s ∧
      retInt s = boolInt p.ok)
:= by
  sorry

end Q798.OpenvdW
end
