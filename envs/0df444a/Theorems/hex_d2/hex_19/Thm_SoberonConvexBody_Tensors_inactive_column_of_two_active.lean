-- Prove2me | Theorems.hex_d2.hex_19.Thm_SoberonConvexBody_Tensors_inactive_column_of_two_active
-- name    : SoberonConvexBody.Tensors.inactive_column_of_two_active
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:57.494131+00:00
-- url     : https://prove2.me/theorems/d219da87-cd1e-53c3-bd3e-3dacec34c673
-- title:
--   Tensors: inactive column of two active
-- statement:
--   With exactly two active linear coordinates, the cubic and quartic
--   equations force one of the two inactive columns to be diagonal.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroAlgebra.lean#L100-L127
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroAlgebra.lean#L100-L127

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.inactive_column_of_two_active
    (a b m01 m02 m03 m12 m13 m23 : Real)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h023 : a * m23 = 0)
    (h012 : a * m12 + b * m02 = 0)
    (h013 : a * m13 + b * m03 = 0)
    (hB : (m01 + a * b) * m23 + m02 * m13 + m03 * m12 = 0) :
    (m02 = 0 /\ m12 = 0 /\ m23 = 0) \/
      (m03 = 0 /\ m13 = 0 /\ m23 = 0) := by sorry
