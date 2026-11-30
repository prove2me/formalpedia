-- Prove2me | Theorems.hex_88.hex_df.Thm_SoberonConvexBody_Tensors_tensor_zero_cubic_residual
-- name    : SoberonConvexBody.Tensors.tensor_zero_cubic_residual
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:52.327624+00:00
-- url     : https://prove2.me/theorems/88df2abf-ad7d-45d0-bbc5-5fe3a5ce091d
-- title:
--   Tensors: tensor zero cubic residual
-- statement:
--   The residual of the last cubic, after eliminating the other three.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L96-L105
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L96-L105

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set

theorem SoberonConvexBody.Tensors.tensor_zero_cubic_residual (tau : Real) (q : Fin 4 -> E4)
    (hz : obstruction tau q = 0) :
    -2 * (q 1 0 * q 2 0 * localB q 3 +
          q 1 0 * q 3 0 * localB q 2 +
          q 2 0 * q 3 0 * localB q 1) + 3 * tau * localD q = 0 := by sorry
