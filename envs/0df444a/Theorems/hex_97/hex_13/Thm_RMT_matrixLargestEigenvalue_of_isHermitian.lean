-- Prove2me | Theorems.hex_97.hex_13.Thm_RMT_matrixLargestEigenvalue_of_isHermitian
-- name    : RMT.matrixLargestEigenvalue_of_isHermitian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:36:43.184661+00:00
-- url     : https://prove2.me/theorems/9713a0c5-fa3e-5bd1-a881-3a6fe0fb06d2
-- title:
--   RMT: matrix Largest Eigenvalue of is Hermitian
-- statement:
--   The RMT construction uses the matrix Largest Eigenvalue of is Hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1479-L1484
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1479-L1484

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72

theorem RMT.matrixLargestEigenvalue_of_isHermitian {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    matrixLargestEigenvalue hn A =
      hA.eigenvaluesToEuclideanLin ⟨0, by simpa using hn⟩ := by sorry
