-- Prove2me | Theorems.hex_d1.hex_05.Thm_Matrix_hasEigenvalue_adjoint_comp_self_sq_singularValues
-- name    : Matrix.hasEigenvalue_adjoint_comp_self_sq_singularValues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:05:26.362641+00:00
-- url     : https://prove2.me/theorems/d105ea1e-712d-569a-a82a-9dea39d1bd3b
-- title:
--   Matrix: has Eigenvalue adjoint comp self sq singular Values
-- statement:
--   The HDP Remark 4.1.4 statement in linear-map form: the square of each singular value is an
--   eigenvalue of the self-adjoint positive operator `A†A`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L117-L123
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L117-L123

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.hasEigenvalue_adjoint_comp_self_sq_singularValues
    (A : Matrix m n 𝕜) {i : ℕ} (hi : i < Fintype.card n) :
    Module.End.HasEigenvalue (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin)
      (A.singularValues i ^ 2) := by sorry
