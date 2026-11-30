-- Prove2me | Theorems.hex_70.hex_68.Thm_LeastSquares_l1ShiftedClass_isStarShaped
-- name    : LeastSquares.l1ShiftedClass_isStarShaped
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:17:49.625278+00:00
-- url     : https://prove2.me/theorems/70688e71-8d7d-57dd-a45f-39014872d9ed
-- title:
--   Least Squares: l1 Shifted Class is Star Shaped
-- statement:
--   The shifted class is star-shaped when θ* ∈ B₁^d(R)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1ShiftedClass.lean#L93-L99
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1ShiftedClass.lean#L93-L99

import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1ShiftedClass_isStarShaped {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) :
    IsStarShaped (l1ShiftedClass d R θ_star) := by sorry
