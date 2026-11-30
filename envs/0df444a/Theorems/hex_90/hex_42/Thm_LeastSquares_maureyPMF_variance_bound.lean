-- Prove2me | Theorems.hex_90.hex_42.Thm_LeastSquares_maureyPMF_variance_bound
-- name    : LeastSquares.maureyPMF_variance_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:56:56.996034+00:00
-- url     : https://prove2.me/theorems/9042533a-81f2-5df4-90df-5a0ea00b0ba9
-- title:
--   Least Squares: maurey PMF variance bound
-- statement:
--   Sum of squared coordinates bound for empirical average
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L321-L396
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L321-L396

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

theorem LeastSquares.maureyPMF_variance_bound (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (hθ : l1norm θ ≤ R)
    (hcol : columnNormBound x) (hn : 0 < n) :
    ∫ o, ∑ i : Fin n, (maureyVec x R o i)^2 ∂(maureyPMF θ R hθ).toMeasure ≤ R * l1norm θ := by sorry
