-- Prove2me | Theorems.hex_b9.hex_a6.Thm_SoberonConvexBody_Tensors_mOperator_eigen_first_zero
-- name    : SoberonConvexBody.Tensors.mOperator_eigen_first_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:09.872621+00:00
-- url     : https://prove2.me/theorems/b9a6e30f-a030-5b14-8ff7-3be512528d6e
-- title:
--   Tensors: m Operator eigen first zero
-- statement:
--   The matrix M has no nonzero eigenvector perpendicular to the first
--   coordinate direction. This conclusion is proved for the concrete matrix,
--   not assumed as a spectral hypothesis.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroAlgebra.lean#L151-L165
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroAlgebra.lean#L151-L165

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.mOperator_eigen_first_zero
    (x : E4) (lam : Real) (hx : x 0 = 0)
    (he : mOperator x = lam • x) : x = 0 := by sorry
