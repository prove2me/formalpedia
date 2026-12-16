-- Prove2me | Theorems.hex_9f.hex_85.Thm_P2M_GlobalTheory_FrameB_thU_det_y__e83967a1b1ea
-- name    : P2M_GlobalTheory_FrameB_thU_det_y__e83967a1b1ea
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:44:36.589022+00:00
-- url     : https://prove2.me/theorems/9f85e661-7a12-57bc-a950-b8c6592ef3b0
-- title:
--   P2 M Global Theory Frame B th U det y  e83967a1b1ea: P2 M Global Theory Frame B th U det y  e83967a1b1ea
-- statement:
--   The P2 M Global Theory Frame B th U det y  e83967a1b1ea construction uses the P2 M Global Theory Frame B th U det y  e83967a1b1ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EquivFrameBTheta.lean#L221-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EquivFrameBTheta.lean#L221-L223

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Finset
noncomputable section
open GlobalTheory GlobalTheory.FrameB
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {Kc : Type} [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ}
  {U W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc}
  {κ : ∀ v : X.Pl, Fin (X.G.P.n' v) → Kc}

theorem P2M_GlobalTheory_FrameB_thU_det_y__e83967a1b1ea (hW : ∀ v s, (W v s).det ≠ 0) (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    thU X Kc j U (yMat X Kc j v s).det = cD X Kc j (W v s).det⁻¹ * mapT X Kc j W (yMat X Kc j v s).det := by sorry

alias «GlobalTheory».«FrameB».«thU_det_y'» := P2M_GlobalTheory_FrameB_thU_det_y__e83967a1b1ea
