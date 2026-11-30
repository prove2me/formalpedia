-- Prove2me | Theorems.hex_60.hex_51.Thm_LeastSquares_empColumn_empiricalNorm_le
-- name    : LeastSquares.empColumn_empiricalNorm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:19:12.232804+00:00
-- url     : https://prove2.me/theorems/6051251e-2398-53dd-a5a1-a836a3154a5d
-- title:
--   Least Squares: emp Column empirical Norm le
-- statement:
--   Under column norm bound, ‖X_j‖₂/√n ≤ 1
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L137-L153
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L137-L153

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

theorem LeastSquares.empColumn_empiricalNorm_le (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hcol : columnNormBound x) (j : Fin d) (hn : 0 < n) :
    empiricalNorm n (empColumn x j) ≤ 1 := by sorry
