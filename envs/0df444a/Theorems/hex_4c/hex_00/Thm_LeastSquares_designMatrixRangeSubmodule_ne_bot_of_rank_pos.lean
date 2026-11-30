-- Prove2me | Theorems.hex_4c.hex_00.Thm_LeastSquares_designMatrixRangeSubmodule_ne_bot_of_rank_pos
-- name    : LeastSquares.designMatrixRangeSubmodule_ne_bot_of_rank_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:26.285097+00:00
-- url     : https://prove2.me/theorems/4c006f3d-0f57-5c1e-b927-c3ac2f57071d
-- title:
--   Least Squares: design Matrix Range Submodule ne bot of rank pos
-- statement:
--   The range submodule is nontrivial when rank is positive
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L356-L367
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L356-L367

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.designMatrixRangeSubmodule_ne_bot_of_rank_pos (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hr : 0 < designMatrixRank x) :
    designMatrixRangeSubmodule x ≠ ⊥ := by sorry
