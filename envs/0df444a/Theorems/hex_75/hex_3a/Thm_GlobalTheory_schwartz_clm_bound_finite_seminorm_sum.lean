-- Prove2me | Theorems.hex_75.hex_3a.Thm_GlobalTheory_schwartz_clm_bound_finite_seminorm_sum
-- name    : GlobalTheory.schwartz_clm_bound_finite_seminorm_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:35:17.910798+00:00
-- url     : https://prove2.me/theorems/753afce3-5c17-4cfa-9e44-3868eddc71ac
-- title:
--   Global Theory: schwartz clm bound finite seminorm sum
-- statement:
--   The Global Theory construction uses the schwartz clm bound finite seminorm sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TemperedFunctionalSeminormBound.lean#L6-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TemperedFunctionalSeminormBound.lean#L6-L44

import Mathlib
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TemperedFunctionalSeminormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.schwartz_clm_bound_finite_seminorm_sum {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (T : SchwartzMap D ℂ →L[ℂ] ℂ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ : SchwartzMap D ℂ,
      ‖T φ‖ ≤ C * ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        SchwartzMap.seminorm ℂ m n φ := by sorry
