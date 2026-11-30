-- Prove2me | Theorems.hex_c4.hex_6e.Thm_SoberonConvexBody_Tensors_A_smul_3
-- name    : SoberonConvexBody.Tensors.A_smul_3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:27.070586+00:00
-- url     : https://prove2.me/theorems/c46e6375-ab11-52cc-8e9d-3e091d099ead
-- title:
--   Tensors: A smul 3
-- statement:
--   The Tensors construction uses the A smul 3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L37-L40
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L37-L40

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.A_smul_3 (tau : Real) (a : Real) (x y z : E4) :
    A tau x y (a • z) = a * A tau x y z := by sorry
