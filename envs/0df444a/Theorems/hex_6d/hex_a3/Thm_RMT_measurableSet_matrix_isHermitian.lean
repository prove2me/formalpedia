-- Prove2me | Theorems.hex_6d.hex_a3.Thm_RMT_measurableSet_matrix_isHermitian
-- name    : RMT.measurableSet_matrix_isHermitian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:38:31.275325+00:00
-- url     : https://prove2.me/theorems/6da36681-0244-5345-948e-70302465b57f
-- title:
--   RMT: measurable Set matrix is Hermitian
-- statement:
--   The RMT construction uses the measurable Set matrix is Hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L74-L80
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L74-L80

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

theorem RMT.measurableSet_matrix_isHermitian {n : ℕ} :
    MeasurableSet {A : Matrix (Fin n) (Fin n) ℝ | A.IsHermitian} := by sorry
