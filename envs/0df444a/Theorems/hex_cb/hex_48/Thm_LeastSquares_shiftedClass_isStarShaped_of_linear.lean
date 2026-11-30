-- Prove2me | Theorems.hex_cb.hex_48.Thm_LeastSquares_shiftedClass_isStarShaped_of_linear
-- name    : LeastSquares.shiftedClass_isStarShaped_of_linear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:20:30.203637+00:00
-- url     : https://prove2.me/theorems/cb48cc08-703c-51cb-901e-5700f1b4c015
-- title:
--   Least Squares: shifted Class is Star Shaped of linear
-- statement:
--   The shifted class of linear predictors is star-shaped.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LocalizedBall.lean#L45-L49
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LocalizedBall.lean#L45-L49

import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.shiftedClass_isStarShaped_of_linear {f_star : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf_star : f_star ∈ linearPredictorClass d) :
    IsStarShaped (shiftedClass (linearPredictorClass d) f_star) := by sorry
