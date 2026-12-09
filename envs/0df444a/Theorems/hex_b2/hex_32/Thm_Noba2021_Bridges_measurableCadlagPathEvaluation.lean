-- Prove2me | Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
-- name    : Noba2021.Bridges.measurableCadlagPathEvaluation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:23:17.014238+00:00
-- url     : https://prove2.me/theorems/b2323ff7-fc60-506e-b9d2-9d73a32c1ce8
-- title:
--   Càdlàg evaluation has a joint measurable version on the coordinate path space
-- statement:
--   Take the measurable extended-real limsup of countable evaluations from the right.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.measurableCadlagPathEvaluation :
    ∃ V : (ℝ≥0 → ℝ) × ℝ≥0 → ℝ, Measurable V ∧
      ∀ p : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt p (Ici t) t) →
        ∀ t, V (p,t) = p t := by sorry
