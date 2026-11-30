-- Prove2me | Theorems.hex_51.hex_43.Thm_RMT_matrixBernstein_lieb_one_step_of_integrable_norm_bound
-- name    : RMT.matrixBernstein_lieb_one_step_of_integrable_norm_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:18.162431+00:00
-- url     : https://prove2.me/theorems/51437d5f-cc93-5da2-8516-b799539fe521
-- title:
--   RMT: matrix Bernstein lieb one step of integrable norm bound
-- statement:
--   One unconditional application of HDP Lemma 5.4.9 to a single matrix Bernstein summand.
--
--   This is the one-step Lieb estimate used repeatedly in HDP Step 2 before conditioning is used to
--   turn it into the full recursion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L667-L695
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L667-L695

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

theorem RMT.matrixBernstein_lieb_one_step_of_integrable_norm_bound {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) {K l : ℝ}
    (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin N)
    (hH : H.IsHermitian)
    (h_X_int : Integrable (X i) μ)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    ∫ ω, Matrix.trace (NormedSpace.exp (H + l • X i ω)) ∂μ ≤
      Matrix.trace
        (NormedSpace.exp (H + CFC.log (matrixBernsteinIndividualMgf μ X l i))) := by sorry
