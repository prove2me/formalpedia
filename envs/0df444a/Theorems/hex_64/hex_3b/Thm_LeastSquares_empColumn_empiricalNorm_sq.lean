-- Prove2me | Theorems.hex_64.hex_3b.Thm_LeastSquares_empColumn_empiricalNorm_sq
-- name    : LeastSquares.empColumn_empiricalNorm_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:56:43.27516+00:00
-- url     : https://prove2.me/theorems/643b8430-9666-5c1c-b1cf-163a636dddc9
-- title:
--   Least Squares: emp Column empirical Norm sq
-- statement:
--   The squared empirical norm of column j equals (1/n) Σᵢ (xᵢ)ⱼ²
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L126-L128
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L126-L128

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

theorem LeastSquares.empColumn_empiricalNorm_sq (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (empiricalNorm n (empColumn x j))^2 = (n : ℝ)⁻¹ * ∑ i : Fin n, (empColumn x j i)^2 := by sorry
