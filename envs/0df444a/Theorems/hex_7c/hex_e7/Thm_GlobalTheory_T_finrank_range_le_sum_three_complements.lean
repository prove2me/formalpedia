-- Prove2me | Theorems.hex_7c.hex_e7.Thm_GlobalTheory_T_finrank_range_le_sum_three_complements
-- name    : GlobalTheory.T.finrank_range_le_sum_three_complements
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:10:56.38682+00:00
-- url     : https://prove2.me/theorems/7ce76628-1ab0-42c3-9d0d-f010abe8b04c
-- title:
--   T: finrank range le sum three complements
-- statement:
--   The T construction uses the finrank range le sum three complements property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankRangeLeSumThreeComplementsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankRangeLeSumThreeComplementsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_3c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankRangeLeSumThreeComplements
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_f2.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankRangeLeSumThreeComplementsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finrank_range_le_sum_three_complements : ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (P a b : Module.End ℂ M), Module.finrank ℂ (LinearMap.range P) ≤ Module.finrank ℂ (LinearMap.range (a * b * P)) + Module.finrank ℂ (LinearMap.range ((1 - a) * P)) + Module.finrank ℂ (LinearMap.range ((1 - b) * P)) := by sorry
