-- Prove2me | Theorems.hex_d2.hex_25.Thm_LeastSquares_l1_covering_implies_empirical_covering
-- name    : LeastSquares.l1_covering_implies_empirical_covering
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:18:17.049159+00:00
-- url     : https://prove2.me/theorems/d22597a2-be34-5421-a943-d0314bf5dc70
-- title:
--   Least Squares: l1 covering implies empirical covering
-- statement:
--   Corollary: Under column norm bound, covering in ‖·‖₁ gives covering in ‖·‖_n
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L128-L140
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L128-L140

import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1_covering_implies_empirical_covering (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hcol : columnNormBound x) (hn : 0 < n)
    {S : Set (EuclideanSpace ℝ (Fin d))} {T : Finset (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (hT : ∀ θ ∈ S, ∃ θ' ∈ T, l1norm (θ - θ') ≤ ε) :
    ∀ θ ∈ S, ∃ θ' ∈ T, empiricalNorm n (fun i => @inner ℝ _ _ (θ - θ') (x i)) ≤ ε := by sorry
