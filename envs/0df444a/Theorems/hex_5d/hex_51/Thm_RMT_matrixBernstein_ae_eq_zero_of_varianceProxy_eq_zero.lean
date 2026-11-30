-- Prove2me | Theorems.hex_5d.hex_51.Thm_RMT_matrixBernstein_ae_eq_zero_of_varianceProxy_eq_zero
-- name    : RMT.matrixBernstein_ae_eq_zero_of_varianceProxy_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:33.915346+00:00
-- url     : https://prove2.me/theorems/5d51cb00-61d8-5999-a981-2a0ee3791b86
-- title:
--   RMT: matrix Bernstein ae eq zero of variance Proxy eq zero
-- statement:
--   Zero variance forces every Hermitian summand to vanish almost surely.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L2734-L2815
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L2734-L2815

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

theorem RMT.matrixBernstein_ae_eq_zero_of_varianceProxy_eq_zero
    {n N : ℕ}
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h_square_integrable : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hσ : matrixBernsteinVarianceProxy μ X = 0) :
    ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 := by sorry
