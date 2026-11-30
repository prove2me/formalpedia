-- Prove2me | Theorems.hex_52.hex_20.Thm_GaussianMeasure_linear_centered_tail_bound_stdGaussianPi
-- name    : GaussianMeasure.linear_centered_tail_bound_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:30:42.775653+00:00
-- url     : https://prove2.me/theorems/5220d4cb-61d0-5925-8d50-00ccc89d97b7
-- title:
--   Gaussian Measure: linear centered tail bound std Gaussian Pi
-- statement:
--   Tail bound for centered linear combination (mean is 0)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L413-L420
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L413-L420

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.linear_centered_tail_bound_stdGaussianPi (a : Fin n → ℝ) (u : ℝ)
    (hu : 0 < u) (ha : 0 < ∑ i, (a i)^2) :
    (stdGaussianPi n
      {w | u ≤ (∑ i, a i * w i) - ∫ w', ∑ i, a i * w' i ∂(stdGaussianPi n)}).toReal ≤
      exp (-u^2 / (2 * ∑ i, (a i)^2)) := by sorry
