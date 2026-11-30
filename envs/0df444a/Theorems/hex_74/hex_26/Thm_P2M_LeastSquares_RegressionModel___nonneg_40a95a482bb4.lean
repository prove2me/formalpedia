-- Prove2me | Theorems.hex_74.hex_26.Thm_P2M_LeastSquares_RegressionModel___nonneg_40a95a482bb4
-- name    : P2M_LeastSquares_RegressionModel___nonneg_40a95a482bb4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:07:40.724361+00:00
-- url     : https://prove2.me/theorems/742671ee-29f1-5491-9000-eb97f898bffd
-- title:
--   P2 M Least Squares Regression Model   nonneg 40a95a482bb4: P2 M Least Squares Regression Model   nonneg 40a95a482bb4
-- statement:
--   σ is non-negative
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L281-L282
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Defs.lean#L281-L282

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
variable {n : ℕ}

theorem P2M_LeastSquares_RegressionModel___nonneg_40a95a482bb4 (M : RegressionModel n X) : 0 ≤ M.σ := by sorry

alias «LeastSquares».«RegressionModel».«σ_nonneg» := P2M_LeastSquares_RegressionModel___nonneg_40a95a482bb4
