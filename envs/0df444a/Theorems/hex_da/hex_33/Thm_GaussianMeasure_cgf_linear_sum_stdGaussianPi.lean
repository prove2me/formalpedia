-- Prove2me | Theorems.hex_da.hex_33.Thm_GaussianMeasure_cgf_linear_sum_stdGaussianPi
-- name    : GaussianMeasure.cgf_linear_sum_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:53.051828+00:00
-- url     : https://prove2.me/theorems/da339624-ffc9-5ad8-80f7-6b60e5ae444e
-- title:
--   Gaussian Measure: cgf linear sum std Gaussian Pi
-- statement:
--   CGF of linear sum ∑ aᵢwᵢ
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L167-L186
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L167-L186

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.cgf_linear_sum_stdGaussianPi (a : Fin n → ℝ) (t : ℝ) :
    cgf (fun w : Fin n → ℝ => ∑ i, a i * w i) (stdGaussianPi n) t =
      ∑ i : Fin n, (t * a i)^2 / 2 := by sorry
