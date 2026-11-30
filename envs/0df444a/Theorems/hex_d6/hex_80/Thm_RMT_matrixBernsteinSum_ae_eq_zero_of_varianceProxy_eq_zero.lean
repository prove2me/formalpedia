-- Prove2me | Theorems.hex_d6.hex_80.Thm_RMT_matrixBernsteinSum_ae_eq_zero_of_varianceProxy_eq_zero
-- name    : RMT.matrixBernsteinSum_ae_eq_zero_of_varianceProxy_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:36.941266+00:00
-- url     : https://prove2.me/theorems/d6801f0a-c4a1-5b53-85c3-58c450183b33
-- title:
--   RMT: matrix Bernstein Sum ae eq zero of variance Proxy eq zero
-- statement:
--   Zero variance forces the matrix Bernstein sum to vanish almost surely.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L2818-L2831
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L2818-L2831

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

theorem RMT.matrixBernsteinSum_ae_eq_zero_of_varianceProxy_eq_zero
    {n N : ℕ}
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hσ : matrixBernsteinVarianceProxy μ X = 0) :
    ∀ᵐ ω ∂μ, matrixBernsteinSum X ω = 0 := by sorry
