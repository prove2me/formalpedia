-- Prove2me | Theorems.hex_4d.hex_0f.Thm_RMT_trace_exp_le_card_mul_exp_norm_of_isHermitian
-- name    : RMT.trace_exp_le_card_mul_exp_norm_of_isHermitian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:41.142359+00:00
-- url     : https://prove2.me/theorems/4d0f972e-7b24-5b0f-bd18-bac9611df471
-- title:
--   RMT: trace exp le card mul exp norm of is Hermitian
-- statement:
--   `tr exp(A) ≤ n exp(‖A‖)` for real Hermitian `n × n` matrices.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1528-L1544
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1528-L1544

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
omit [MeasurableSpace Ω]

theorem RMT.trace_exp_le_card_mul_exp_norm_of_isHermitian {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Matrix.trace (NormedSpace.exp A) ≤ (n : ℝ) * Real.exp ‖A‖ := by sorry
