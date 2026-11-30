-- Prove2me | Theorems.hex_a9.hex_4c.Thm_RMT_matrixBernstein_lieb_recursion_of_independent
-- name    : RMT.matrixBernstein_lieb_recursion_of_independent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:26.228153+00:00
-- url     : https://prove2.me/theorems/a94cbf1a-eabc-58ef-81f1-29cd7c51fc1a
-- title:
--   RMT: matrix Bernstein lieb recursion of independent
-- statement:
--   Arbitrary finite-family HDP Step 2 recursion.
--
--   The proof transports the independent family to its joint law on the finite product space, applies
--   the product-space recursion, and transports the trace MGF and individual matrix MGFs back.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L913-L1043
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L913-L1043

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

theorem RMT.matrixBernstein_lieb_recursion_of_independent {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (h_independent : MatrixBernsteinIndependent X μ)
    (h_integrable : ∀ i, Integrable (X i) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (htrace_int :
      Integrable
        (fun ω => Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω))) μ) :
    matrixBernsteinTraceMgf μ X l ≤
      Matrix.trace (NormedSpace.exp (matrixBernsteinLogMgfSum μ X l)) := by sorry
