-- Prove2me | Theorems.hex_76.hex_de.Thm_LeastSquares_sqrtEntropy_linearLocalizedBall_le
-- name    : LeastSquares.sqrtEntropy_linearLocalizedBall_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:04:52.278623+00:00
-- url     : https://prove2.me/theorems/76de6490-89f0-5df2-ab91-1df678be66aa
-- title:
--   Least Squares: sqrt Entropy linear Localized Ball le
-- statement:
--   The square root entropy of the linear localized ball is bounded by √(d · log(1 + 2δ/ε)).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L187-L193
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L187-L193

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.sqrtEntropy_linearLocalizedBall_le (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hinj : Function.Injective (designMatrixMul x)) :
    sqrtEntropy ε (linearLocalizedBallImage n d δ x) ≤ Real.sqrt (d * Real.log (1 + 2 * δ / ε)) := by sorry
