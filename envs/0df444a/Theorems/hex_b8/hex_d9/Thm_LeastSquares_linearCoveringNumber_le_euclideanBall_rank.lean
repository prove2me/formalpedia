-- Prove2me | Theorems.hex_b8.hex_d9.Thm_LeastSquares_linearCoveringNumber_le_euclideanBall_rank
-- name    : LeastSquares.linearCoveringNumber_le_euclideanBall_rank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:04:17.210158+00:00
-- url     : https://prove2.me/theorems/b8d90ca9-0cd2-5ce4-abb5-ee0b079e1362
-- title:
--   Least Squares: linear Covering Number le euclidean Ball rank
-- statement:
--   Covering number bound via r-dimensional Euclidean ball where r = rank(X).
--
--       N(s, B_n(δ), ‖·‖_n) ≤ N(s√n, B_2^r(δ√n), ‖·‖_2) where r = designMatrixRank x
--
--       This generalizes linearCoveringNumber_le_euclideanBall_d by replacing the full-rank
--       assumption (hinj) with the weaker assumption that rank > 0. The covering number
--       bound uses the actual rank r instead of the ambient dimension d.
--
--       The proof follows the same structure as the full-rank case:
--       1. linearCoveringNumber = coveringNumber of euclideanLocalizedBall
--       2. euclideanLocalizedBall = B_2^n(δ√n) ∩ range(X)
--       3. range(X) is an r-dimensional subspace (where r = rank(X))
--       4. Any r-dimensional subspace is isometrically isomorphic to ℝ^r
--       5. Under this isometry, B_2^n(R) ∩ range(X) maps to B_2^r(R)
--       6. Covering numbers are preserved under isometric bijections
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L536-L581
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L536-L581

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linearCoveringNumber_le_euclideanBall_rank (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {s δ : ℝ}
    (hr : 0 < designMatrixRank x) :
    linearCoveringNumber n d s δ x ≤
    coveringNumber (s * Real.sqrt n)
      (Metric.closedBall 0 (δ * Real.sqrt n) : Set (EuclideanSpace ℝ (Fin (designMatrixRank x)))) := by sorry
