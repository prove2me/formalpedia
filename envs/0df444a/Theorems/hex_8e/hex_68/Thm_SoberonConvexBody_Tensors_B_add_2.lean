-- Prove2me | Theorems.hex_8e.hex_68.Thm_SoberonConvexBody_Tensors_B_add_2
-- name    : SoberonConvexBody.Tensors.B_add_2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:38.366186+00:00
-- url     : https://prove2.me/theorems/8e6846bb-8f06-5503-827e-d503b50681a5
-- title:
--   Tensors: B add 2
-- statement:
--   The Tensors construction uses the B add 2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L62-L65
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L62-L65

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.B_add_2 (w x y z v : E4) :
    B w (x + v) y z = B w x y z + B w v y z := by sorry
