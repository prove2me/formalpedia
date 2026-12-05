-- Prove2me | Theorems.hex_a4.hex_f4.Thm_GlobalTheory_LeviCut_GridProof_commute_diag_rootP
-- name    : GlobalTheory.LeviCut.GridProof.commute_diag_rootP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T18:23:18.715156+00:00
-- url     : https://prove2.me/theorems/a4f4097e-3d80-515a-8f86-56628709fc30
-- title:
--   Grid Proof: commute diag root P
-- statement:
--   The Grid Proof construction uses the commute diag root P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L85-L89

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

theorem GlobalTheory.LeviCut.GridProof.commute_diag_rootP (hD : GlRel N D) (K : ℕ) {c i j : ℕ} (hc : c < N) (hi : i < N) (hj : j < N) :
    Commute (D c c) (rootP D K i j) := by sorry
