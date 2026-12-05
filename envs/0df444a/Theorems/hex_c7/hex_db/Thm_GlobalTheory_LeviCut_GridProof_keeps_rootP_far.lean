-- Prove2me | Theorems.hex_c7.hex_db.Thm_GlobalTheory_LeviCut_GridProof_keeps_rootP_far
-- name    : GlobalTheory.LeviCut.GridProof.keeps_rootP_far
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:45:56.057489+00:00
-- url     : https://prove2.me/theorems/c7dbc64f-6266-54fe-a30a-7e2565174464
-- title:
--   Grid Proof: keeps root P far
-- statement:
--   The Grid Proof construction uses the keeps root P far property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L102-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L102-L107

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

theorem GlobalTheory.LeviCut.GridProof.keeps_rootP_far (hD : GlRel N D) (K : ℕ) {k i j : ℕ} (hk : k + 1 < N) (hi : i < N) (hj : j < N)
    (hik : i ≠ k) (hik' : i ≠ k + 1) (hjk : j ≠ k) (hjk' : j ≠ k + 1) : Keeps (PZ N D k) (rootP D K i j) := by sorry
