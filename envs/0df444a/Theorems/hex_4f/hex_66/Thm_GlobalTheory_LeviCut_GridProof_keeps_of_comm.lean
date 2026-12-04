-- Prove2me | Theorems.hex_4f.hex_66.Thm_GlobalTheory_LeviCut_GridProof_keeps_of_comm
-- name    : GlobalTheory.LeviCut.GridProof.keeps_of_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:36:42.548176+00:00
-- url     : https://prove2.me/theorems/4f66b847-c0cc-5382-915b-a0c221a19a26
-- title:
--   Grid Proof: keeps of comm
-- statement:
--   The Grid Proof construction uses the keeps of comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L97-L100

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {N : ℕ} {D : ℕ → ℕ → Module.End ℚ W}

theorem GlobalTheory.LeviCut.GridProof.keeps_of_comm {k : ℕ} {f : Module.End ℚ W} (hc : ∀ c < N, Commute (D c c) f)
    (hk : Commute (D k (k + 1)) f) : Keeps (PZ N D k) f := by sorry
