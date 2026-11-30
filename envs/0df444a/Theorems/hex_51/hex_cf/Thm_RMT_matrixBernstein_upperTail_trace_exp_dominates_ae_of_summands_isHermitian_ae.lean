-- Prove2me | Theorems.hex_51.hex_cf.Thm_RMT_matrixBernstein_upperTail_trace_exp_dominates_ae_of_summands_isHermitian_ae
-- name    : RMT.matrixBernstein_upperTail_trace_exp_dominates_ae_of_summands_isHermitian_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:15.606676+00:00
-- url     : https://prove2.me/theorems/51cf5c96-c4ca-5d1f-bde1-d3f8e54d1296
-- title:
--   RMT: matrix Bernstein upper Tail trace exp dominates ae of summands is Hermitian ae
-- statement:
--   The upper-tail trace-exponential domination follows from a.e. Hermitian summands.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1894-L1903
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1894-L1903

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72

theorem RMT.matrixBernstein_upperTail_trace_exp_dominates_ae_of_summands_isHermitian_ae {n N : ℕ}
    {μ : Measure Ω} (hn : 0 < n) {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    {l t : ℝ} (hl : 0 ≤ l) :
    ∀ᵐ ω ∂μ,
      ω ∈ matrixBernsteinUpperTailEvent hn X t →
        Real.exp (l * t) ≤
          Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) := by sorry
