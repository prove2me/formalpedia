-- Prove2me | Theorems.hex_8b.hex_8f.Thm_LeastSquares_l1LocalizedBall_eq_localizedBall
-- name    : LeastSquares.l1LocalizedBall_eq_localizedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:18:30.870921+00:00
-- url     : https://prove2.me/theorems/8b8f290b-ba22-528d-801d-03053d8667d7
-- title:
--   Least Squares: l1 Localized Ball eq localized Ball
-- statement:
--   Alternative characterization using localizedBall
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L48-L50
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L48-L50

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1LocalizedBall_eq_localizedBall (d : ℕ) (R δ : ℝ) (θ_star : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    l1LocalizedBall d R δ θ_star x = localizedBall (l1ShiftedClass d R θ_star) δ x := by sorry
