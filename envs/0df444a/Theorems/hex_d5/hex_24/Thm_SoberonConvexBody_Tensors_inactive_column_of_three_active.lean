-- Prove2me | Theorems.hex_d5.hex_24.Thm_SoberonConvexBody_Tensors_inactive_column_of_three_active
-- name    : SoberonConvexBody.Tensors.inactive_column_of_three_active
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:06.672993+00:00
-- url     : https://prove2.me/theorems/d5241402-5b78-5f6c-9a26-62c9bfaf864d
-- title:
--   Tensors: inactive column of three active
-- statement:
--   Three active linear coordinates force the three off-diagonal entries
--   in the inactive column to vanish.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroAlgebra.lean#L78-L96
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroAlgebra.lean#L78-L96

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.inactive_column_of_three_active
    (a b c m03 m13 m23 : Real)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h013 : a * m13 + b * m03 = 0)
    (h023 : a * m23 + c * m03 = 0)
    (h123 : b * m23 + c * m13 = 0) :
    m03 = 0 /\ m13 = 0 /\ m23 = 0 := by sorry
