-- Prove2me | Theorems.hex_62.hex_6c.Thm_LeastSquares_linear_bddAbove_at_radius
-- name    : LeastSquares.linear_bddAbove_at_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:09:09.23985+00:00
-- url     : https://prove2.me/theorems/626c0917-7038-5452-9ee4-ca140a4936f4
-- title:
--   Least Squares: linear bdd Above at radius
-- statement:
--   Boundedness of empirical process values at any positive radius for linear predictors.
--   The bound follows from Cauchy-Schwarz: the empirical process is bounded by ‖w‖ · u.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L234-L298
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L234-L298

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linear_bddAbove_at_radius (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ} (hu : 0 < u)
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf_star : f_star ∈ linearPredictorClass d) :
    ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall (shiftedClass (linearPredictorClass d) f_star) u x,
      y = |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|} := by sorry
