-- Prove2me | Theorems.hex_4a.hex_d8.Thm_GaussianMeasure_linear_two_sided_tail_bound_stdGaussianPi
-- name    : GaussianMeasure.linear_two_sided_tail_bound_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:30:32.598068+00:00
-- url     : https://prove2.me/theorems/4ad8d4c2-48c4-5d0b-a4e9-9675a81d9285
-- title:
--   Gaussian Measure: linear two sided tail bound std Gaussian Pi
-- statement:
--   Two-sided tail bound for linear functions of Gaussians
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L244-L284
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L244-L284

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.linear_two_sided_tail_bound_stdGaussianPi (a : Fin n → ℝ) (u : ℝ)
    (hu : 0 < u) (ha : 0 < ∑ i, (a i)^2) :
    (stdGaussianPi n {w | u ≤ |∑ i, a i * w i|}).toReal ≤
      2 * exp (-u^2 / (2 * ∑ i, (a i)^2)) := by sorry
