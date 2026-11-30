-- Prove2me | Theorems.hex_c2.hex_e9.Thm_Matrix_conjTranspose_mul_self_toEuclideanLin
-- name    : Matrix.conjTranspose_mul_self_toEuclideanLin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:03:33.793967+00:00
-- url     : https://prove2.me/theorems/c2e9f2c2-b880-5280-9e62-f4f0d44e336e
-- title:
--   Matrix: conj Transpose mul self to Euclidean Lin
-- statement:
--   The Euclidean linear map associated to `Aᴴ * A` is `A† ∘ A`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L126-L132
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L126-L132

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.conjTranspose_mul_self_toEuclideanLin [DecidableEq m] (A : Matrix m n 𝕜) :
    (Aᴴ * A).toEuclideanLin = LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin := by sorry
