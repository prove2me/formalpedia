-- Prove2me | Theorems.hex_8c.hex_34.Thm_RMT_matrixBernstein_upperTail_le_of_trace_mgf_bound
-- name    : RMT.matrixBernstein_upperTail_le_of_trace_mgf_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:47.945407+00:00
-- url     : https://prove2.me/theorems/8c34a384-7419-5472-a754-ce128de7b819
-- title:
--   RMT: matrix Bernstein upper Tail le of trace mgf bound
-- statement:
--   HDP Step 1 for the upper spectral tail at a fixed value of `λ`.
--
--   If `tr exp(λS)` pointwise dominates `exp(λt)` on the event `λmax(S) ≥ t` and its expectation is
--   bounded by `B`, then Markov's inequality gives
--   `P{λmax(S) ≥ t} ≤ exp(-λt) B`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1360-L1398
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1360-L1398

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

theorem RMT.matrixBernstein_upperTail_le_of_trace_mgf_bound {n N : ℕ}
    (hn : 0 < n) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {l t B : ℝ}
    (htrace_nonneg : 0 ≤ᵐ[μ]
      fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)))
    (htrace_int : Integrable
      (fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))) μ)
    (hdom : ∀ᵐ ω ∂μ,
      ω ∈ matrixBernsteinUpperTailEvent hn X t →
        Real.exp (l * t) ≤
          Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)))
    (hmgf : matrixBernsteinTraceMgf μ X l ≤ B) :
    (μ (matrixBernsteinUpperTailEvent hn X t)).toReal ≤ Real.exp (-(l * t)) * B := by sorry
