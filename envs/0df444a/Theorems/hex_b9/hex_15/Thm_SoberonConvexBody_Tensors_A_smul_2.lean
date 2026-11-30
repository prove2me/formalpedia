-- Prove2me | Theorems.hex_b9.hex_15.Thm_SoberonConvexBody_Tensors_A_smul_2
-- name    : SoberonConvexBody.Tensors.A_smul_2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:32.584035+00:00
-- url     : https://prove2.me/theorems/b915b559-32c9-47b1-81cc-9fcd68e72c2d
-- title:
--   Tensors: A smul 2
-- statement:
--   The Tensors construction uses the A smul 2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L27-L30
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L27-L30

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.A_smul_2 (tau : Real) (a : Real) (x y z : E4) :
    A tau x (a • y) z = a * A tau x y z := by sorry
