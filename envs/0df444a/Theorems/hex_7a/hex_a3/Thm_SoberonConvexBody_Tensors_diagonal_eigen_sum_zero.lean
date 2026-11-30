-- Prove2me | Theorems.hex_7a.hex_a3.Thm_SoberonConvexBody_Tensors_diagonal_eigen_sum_zero
-- name    : SoberonConvexBody.Tensors.diagonal_eigen_sum_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:55:13.562271+00:00
-- url     : https://prove2.me/theorems/7aa33a77-29d3-55c6-a159-664cbc83c10d
-- title:
--   Tensors: diagonal eigen sum zero
-- statement:
--   The diagonal entries 1, 2, 4 are distinct, and no corresponding
--   nonzero eigenvector has coordinates summing to zero.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroAlgebra.lean#L131-L141
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroAlgebra.lean#L131-L141

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.diagonal_eigen_sum_zero
    (a b c lam : Real)
    (hs : a + b + c = 0)
    (h1 : (lam - 1) * a = 0)
    (h2 : (lam - 2) * b = 0)
    (h4 : (lam - 4) * c = 0) :
    a = 0 /\ b = 0 /\ c = 0 := by sorry
