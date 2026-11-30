-- Prove2me | Theorems.hex_65.hex_8e.Thm_LeastSquares_dudleyIntegrand_linearLocalizedBall_rank_le
-- name    : LeastSquares.dudleyIntegrand_linearLocalizedBall_rank_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:03:35.016928+00:00
-- url     : https://prove2.me/theorems/658e5d3e-bc66-560a-a073-12ad017b9f50
-- title:
--   Least Squares: dudley Integrand linear Localized Ball rank le
-- statement:
--   The dudleyIntegrand bound using rank.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L747-L754
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean#L747-L754

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.dudleyIntegrand_linearLocalizedBall_rank_le (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hr : 0 < designMatrixRank x) :
    dudleyIntegrand ε (linearLocalizedBallImage n d δ x) ≤
    ENNReal.ofReal (Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε))) := by sorry
