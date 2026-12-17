-- Prove2me | Theorems.hex_72.hex_2a.Thm_Q789_stepStpPre_q853x
-- name    : Q789.stepStpPre_q853x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T17:14:56.436668+00:00
-- url     : https://prove2.me/theorems/722aeb53-fa88-512a-b0c3-20d156638b11
-- title:
--   Q789.stepStpPre_q853x (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q789`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem stepStpPre_q853x (pcv : BitVec 64) (o : Nat) (r1 r2 : Reg) (off sp : BitVec 64)
--       (v1 v2 : Bool → BitVec 64)
--       (hdec : decode (word o) = some (.stp .W64 r1 r2 (.PreIndex .sp off)))
--       (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
--       (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
--       (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
--       (hsp : ∀ b, (S b).sp = sp) (hal : ∀ b, (S b).spAligned = true)
--       (hw1 : ∀ b, RwN (S b).mem (sp + off) 8) (hw2 : ∀ b, RwN (S b).mem (sp + off + 8#64) 8)
--       (hv1 : ∀ b, (S b).readReg64 r1 = v1 b) (hv2 : ∀ b, (S b).readReg64 r2 = v2 b)
--       (h : Reach k s₀ (fun b => { S b with
--         mem := ((S b).mem.write64 (sp + off) (v1 b)).write64 (sp + off + 8#64) (v2 b),
--         sp := sp + off, pc := pcv + 4#64 }) Q)
--       (hno : (sp + off).toNat ≤ sp.toNat)
--       (hm : ¬ InMain pcv := by unfold InMain; decide) :
--       Reach k s₀ S Q
--   ```
--
--   **Definitions.** The statement is written with `Q789.Good`, `Q789.Reach`, `Q789.RwN` and `Q789.word` (definitions bundle `Q853X000` of this split).
--
--   **Used by.** The proofs of `Q791.Ctx.ctx_cleanup_q853x`, `Q791.Ctx.ctx_getIv_q853x`, `Q791.Ctx.ctx_tagLen_q853x`, `Q798.Init.ctx_free_q853x`, `Q798.Init.ctx_initDir_q853x`, `Q798.Init.ctx_init_q853x`, `Q798.Init.ctx_new_q853x`, `Q798.Init.dir_pathC_q853x`, `Q798.Init.init_pathA_q853x`, `Q798.Init.init_prefix_q853x`, `Q798.Init.new_pro_q853x`, `Q798.OpenvX.ctx_openv_q853x` and `Q798.OpenvX.from_setup_q853x` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_c0.hex_8d.Def_Q853X000

section

open Arm64 ChachaPolyCt

namespace Q789

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem stepStpPre_q853x (pcv : BitVec 64) (o : Nat) (r1 r2 : Reg) (off sp : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.stp .W64 r1 r2 (.PreIndex .sp off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = sp) (hal : ∀ b, (S b).spAligned = true)
    (hw1 : ∀ b, RwN (S b).mem (sp + off) 8) (hw2 : ∀ b, RwN (S b).mem (sp + off + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 r1 = v1 b) (hv2 : ∀ b, (S b).readReg64 r2 = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write64 (sp + off) (v1 b)).write64 (sp + off + 8#64) (v2 b),
      sp := sp + off, pc := pcv + 4#64 }) Q)
    (hno : (sp + off).toNat ≤ sp.toNat)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  sorry

end Q789
end
