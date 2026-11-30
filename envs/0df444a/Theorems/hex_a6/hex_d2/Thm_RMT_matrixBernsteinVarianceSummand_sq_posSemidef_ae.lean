-- Prove2me | Theorems.hex_a6.hex_d2.Thm_RMT_matrixBernsteinVarianceSummand_sq_posSemidef_ae
-- name    : RMT.matrixBernsteinVarianceSummand_sq_posSemidef_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:37:23.208061+00:00
-- url     : https://prove2.me/theorems/a6d24712-f52f-5d3a-9e4e-faef9b346400
-- title:
--   RMT: matrix Bernstein Variance Summand sq pos Semidef ae
-- statement:
--   The RMT construction uses the matrix Bernstein Variance Summand sq pos Semidef ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L214-L221
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L214-L221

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

theorem RMT.matrixBernsteinVarianceSummand_sq_posSemidef_ae {n N : ℕ}
    {μ : Measure Ω} {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} (i : Fin N)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian) :
    ∀ᵐ ω ∂μ, ((X i ω) ^ 2).PosSemidef := by sorry
