-- Prove2me | Theorems.hex_61.hex_1d.Thm_Noba2021_Bridges_compensatedSineIntegralBound
-- name    : Noba2021.Bridges.compensatedSineIntegralBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:48:41.085123+00:00
-- url     : https://prove2.me/theorems/611d4b11-4dd3-5eaf-b992-4421fa283ee3
-- title:
--   Linear bound for compensated sine integral
-- statement:
--   The compensated sine integral is bounded linearly in a bounded frequency when the large-jump absolute moment is finite.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_00.hex_07.Thm_Noba2021_Bridges_sineCompensatedBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.compensatedSineIntegralBound (μ : Measure ℝ) (hν : IsLevyMeasure μ)
    (hbig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} μ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |t| ≤ 1 →
      |∫ z, Real.sin (t*z) - (if |z| < 1 then t*z else 0) ∂μ| ≤ B*|t| := by sorry
