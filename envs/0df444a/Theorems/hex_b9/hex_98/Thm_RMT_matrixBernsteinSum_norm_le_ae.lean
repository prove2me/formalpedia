-- Prove2me | Theorems.hex_b9.hex_98.Thm_RMT_matrixBernsteinSum_norm_le_ae
-- name    : RMT.matrixBernsteinSum_norm_le_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:17.804377+00:00
-- url     : https://prove2.me/theorems/b998eb0f-b6c4-5b11-94f7-a9be0e446ada
-- title:
--   RMT: matrix Bernstein Sum norm le ae
-- statement:
--   The a.s. summand norm bound gives an a.s. norm bound for the finite matrix sum.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1915-L1928
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1915-L1928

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

theorem RMT.matrixBernsteinSum_norm_le_ae {n N : ℕ} {μ : Measure Ω}
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {K : ℝ}
    (h_norm_bound : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    ∀ᵐ ω ∂μ, ‖matrixBernsteinSum X ω‖ ≤ (N : ℝ) * K := by sorry
