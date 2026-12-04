-- Prove2me | Theorems.hex_7c.hex_80.Thm_finiteHeightMeasureUniqueOfPositiveLaplaceV1
-- name    : finiteHeightMeasureUniqueOfPositiveLaplaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:05:46.577819+00:00
-- url     : https://prove2.me/theorems/7c803ca2-0b69-59ec-807a-dd4fc88090d1
-- title:
--   Finite nonnegative height measure determined by its positive Laplace transforms
-- statement:
--   Embed the height as the second coordinate of a bivariate measure with zero first coordinate, reuse the proved positive bivariate uniqueness theorem, and project back. No assumption at the zero transform and no normalization of killed subprobabilities is required.

import Theorems.hex_2a.hex_b4.Thm_Kyprianou_Ch05_bivariateMeasureEqOfLaplaceV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem finiteHeightMeasureUniqueOfPositiveLaplaceV1
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x)
    (h : ∀ b : ℝ, 0 < b →
      (∫⁻ x, ENNReal.ofReal (Real.exp (-b*x)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-b*x)) ∂ν) : μ = ν  := by sorry
