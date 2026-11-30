-- Prove2me | Theorems.hex_60.hex_83.Thm_SoberonConvexBody_Tensors_B_swap_34
-- name    : SoberonConvexBody.Tensors.B_swap_34
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:16.508904+00:00
-- url     : https://prove2.me/theorems/60837840-6adb-44e0-8917-46032646c995
-- title:
--   Tensors: B swap 34
-- statement:
--   The Tensors construction uses the B swap 34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L102-L105
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L102-L105

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.B_swap_34 (w x y z : E4) :
    B w x y z = B w x z y := by sorry
