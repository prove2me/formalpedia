-- Prove2me | Theorems.hex_5a.hex_f8.Thm_SoberonConvexBody_Tensors_B_add_4
-- name    : SoberonConvexBody.Tensors.B_add_4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:44.193732+00:00
-- url     : https://prove2.me/theorems/5af80ee7-646b-514f-91bb-9c5103fa41e1
-- title:
--   Tensors: B add 4
-- statement:
--   The Tensors construction uses the B add 4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L82-L85
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L82-L85

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.B_add_4 (w x y z v : E4) :
    B w x y (z + v) = B w x y z + B w x y v := by sorry
