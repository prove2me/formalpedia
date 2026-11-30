-- Prove2me | Theorems.hex_4e.hex_8b.Thm_GaussianMeasure_integral_stdGaussianE_eq
-- name    : GaussianMeasure.integral_stdGaussianE_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:25:05.2418+00:00
-- url     : https://prove2.me/theorems/4e8b4cff-290f-53fb-ab10-583f06196552
-- title:
--   Gaussian Measure: integral std Gaussian E eq
-- statement:
--   Transfer of integrals: integrating f over stdGaussianE equals integrating f ∘ e.symm over stdGaussianPi.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L69-L72
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L69-L72

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.integral_stdGaussianE_eq (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x, f x ∂(stdGaussianE n) = ∫ w, f ((EuclideanSpace.equiv (Fin n) ℝ).symm w) ∂(stdGaussianPi n) := by sorry
