-- Prove2me | Theorems.hex_8f.hex_1d.Thm_P2M_LeastSquares_empColumn_empiricalNorm_sq__bc99b1148962
-- name    : P2M_LeastSquares_empColumn_empiricalNorm_sq__bc99b1148962
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:56:43.186374+00:00
-- url     : https://prove2.me/theorems/8f1d2b14-79b2-54e5-8644-a981d2672ad5
-- title:
--   P2 M Least Squares emp Column empirical Norm sq  bc99b1148962: P2 M Least Squares emp Column empirical Norm sq  bc99b1148962
-- statement:
--   The squared empirical norm of column j equals (1/n) ‖designMatrixColumn x j‖²
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L131-L134
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L131-L134

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem P2M_LeastSquares_empColumn_empiricalNorm_sq__bc99b1148962 (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (empiricalNorm n (empColumn x j))^2 = (n : ℝ)⁻¹ * ‖designMatrixColumn x j‖^2 := by sorry

alias «LeastSquares».«empColumn_empiricalNorm_sq'» := P2M_LeastSquares_empColumn_empiricalNorm_sq__bc99b1148962
