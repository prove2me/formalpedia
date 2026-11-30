-- Prove2me | Theorems.hex_b0.hex_2d.Thm_LeastSquares_linear_integrable_at_radius
-- name    : LeastSquares.linear_integrable_at_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:09:11.971092+00:00
-- url     : https://prove2.me/theorems/b02deecd-8d51-5328-baa2-b9a942697453
-- title:
--   Least Squares: linear integrable at radius
-- statement:
--   Integrability of the absolute supremum empirical process at positive radius for linear predictors.
--   This uses the general `localGaussianComplexity_integrand_integrable` lemma for star-shaped sets.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L224-L230
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L224-L230

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linear_integrable_at_radius
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf_star : f_star ∈ linearPredictorClass d) :
    Integrable (fun w => ⨆ h ∈ localizedBall (shiftedClass (linearPredictorClass d) f_star) δ x,
      |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) (stdGaussianPi n) := by sorry
