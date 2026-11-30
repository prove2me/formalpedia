-- Prove2me | Theorems.hex_6b.hex_44.Thm_RMT_matrixBernsteinLogMgfSum_piFamily
-- name    : RMT.matrixBernsteinLogMgfSum_piFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:38:38.742653+00:00
-- url     : https://prove2.me/theorems/6b44d21f-6716-5840-a56c-afb6994f324b
-- title:
--   RMT: matrix Bernstein Log Mgf Sum pi Family
-- statement:
--   The RMT construction uses the matrix Bernstein Log Mgf Sum pi Family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L164-L170
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L164-L170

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

theorem RMT.matrixBernsteinLogMgfSum_piFamily {n N : ℕ}
    (μs : Fin N → Measure (Matrix (Fin n) (Fin n) ℝ))
    [∀ i, IsProbabilityMeasure (μs i)] (l : ℝ) :
    matrixBernsteinLogMgfSum (Measure.pi μs) matrixBernsteinPiFamily l =
      ∑ i : Fin N,
        CFC.log (∫ A : Matrix (Fin n) (Fin n) ℝ, NormedSpace.exp (l • A) ∂μs i) := by sorry
