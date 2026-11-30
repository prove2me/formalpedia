-- Prove2me | Theorems.hex_9b.hex_bc.Thm_SoberonConvexBody_Tensors_tensor_zero_quartic_residual
-- name    : SoberonConvexBody.Tensors.tensor_zero_quartic_residual
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:48.011135+00:00
-- url     : https://prove2.me/theorems/9bbc6bf8-1917-515a-8d5d-6c093a8fdd53
-- title:
--   Tensors: tensor zero quartic residual
-- statement:
--   The exact quartic residual after the same elimination.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L108-L133
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L108-L133

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set

theorem SoberonConvexBody.Tensors.tensor_zero_quartic_residual (tau : Real) (q : Fin 4 -> E4)
    (hz : obstruction tau q = 0) :
    -2 * (localB q 2 * localB q 3 * q 1 0 +
          localB q 1 * localB q 3 * q 2 0 +
          localB q 1 * localB q 2 * q 3 0) -
      q 0 0 * (q 1 0 * q 2 0 * localB q 3 +
        q 1 0 * q 3 0 * localB q 2 + q 2 0 * q 3 0 * localB q 1) +
      3 * (q 0 0)^2 * q 1 0 * q 2 0 * q 3 0 -
      3 * tau * localE q = 0 := by sorry
