-- Prove2me | Theorems.hex_db.hex_2c.Thm_GlobalTheory_LeviCut_GridProof_diag_comm
-- name    : GlobalTheory.LeviCut.GridProof.diag_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:36:21.629522+00:00
-- url     : https://prove2.me/theorems/db2cc821-68a0-56e3-bef4-03ffe1f94313
-- title:
--   Grid Proof: diag comm
-- statement:
--   The Grid Proof construction uses the diag comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L76-L83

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

theorem GlobalTheory.LeviCut.GridProof.diag_comm (hD : GlRel N D) {c i j : ℕ} (hc : c < N) (hi : i < N) (hj : j < N) :
    D c c * D i j - D i j * D c c = ((if c = i then 1 else 0) - (if c = j then 1 else 0) : ℚ) • D i j := by sorry
