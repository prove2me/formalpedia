-- Prove2me | Theorems.hex_5f.hex_a8.Thm_GlobalTheory_RowChoice_exists_le_norm_mulVec
-- name    : GlobalTheory.RowChoice.exists_le_norm_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:24.08769+00:00
-- url     : https://prove2.me/theorems/5fa816a6-09b8-4ded-881d-64208b9299b3
-- title:
--   Row Choice: exists le norm mul Vec
-- statement:
--   The Row Choice construction uses the exists le norm mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodCharacterUniformlyAwayFromOne.lean#L38-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodCharacterUniformlyAwayFromOne.lean#L38-L51

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_47.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterUniformlyAwayFromOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RowChoice

theorem GlobalTheory.RowChoice.exists_le_norm_mulVec {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsSiegel Ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : Fin g → ℝ, ‖x‖ ≤ K * ‖Ω.map Complex.im *ᵥ x‖ := by sorry
