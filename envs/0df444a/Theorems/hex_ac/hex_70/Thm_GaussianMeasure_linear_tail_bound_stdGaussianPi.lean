-- Prove2me | Theorems.hex_ac.hex_70.Thm_GaussianMeasure_linear_tail_bound_stdGaussianPi
-- name    : GaussianMeasure.linear_tail_bound_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:44.476157+00:00
-- url     : https://prove2.me/theorems/ac708748-ab03-5cdc-8195-8db1be1dab24
-- title:
--   Gaussian Measure: linear tail bound std Gaussian Pi
-- statement:
--   One-sided tail bound for linear functions of Gaussians
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L228-L241
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L228-L241

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.linear_tail_bound_stdGaussianPi (a : Fin n → ℝ) (u : ℝ) (hu : 0 < u)
    (ha : 0 < ∑ i, (a i)^2) :
    (stdGaussianPi n {w | u ≤ ∑ i, a i * w i}).toReal ≤
      exp (-u^2 / (2 * ∑ i, (a i)^2)) := by sorry
