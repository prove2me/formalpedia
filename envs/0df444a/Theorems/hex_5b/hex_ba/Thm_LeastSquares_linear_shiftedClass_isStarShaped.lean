-- Prove2me | Theorems.hex_5b.hex_ba.Thm_LeastSquares_linear_shiftedClass_isStarShaped
-- name    : LeastSquares.linear_shiftedClass_isStarShaped
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:09:11.951296+00:00
-- url     : https://prove2.me/theorems/5bbae6d0-7597-5efa-bfe1-69c465e18107
-- title:
--   Least Squares: linear shifted Class is Star Shaped
-- statement:
--   For f_star ∈ linearPredictorClass d, the shifted class is star-shaped.
--   This follows because the shifted class equals the original for linear predictors.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L52-L56
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean#L52-L56

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linear_shiftedClass_isStarShaped {f_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_star : f_star ∈ linearPredictorClass d) :
    IsStarShaped (shiftedClass (linearPredictorClass d) f_star) := by sorry
