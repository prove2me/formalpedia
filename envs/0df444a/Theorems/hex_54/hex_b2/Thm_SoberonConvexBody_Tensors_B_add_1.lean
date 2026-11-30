-- Prove2me | Theorems.hex_54.hex_b2.Thm_SoberonConvexBody_Tensors_B_add_1
-- name    : SoberonConvexBody.Tensors.B_add_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:24.701288+00:00
-- url     : https://prove2.me/theorems/54b2eac7-f51f-559d-80c5-730309f5628b
-- title:
--   Tensors: B add 1
-- statement:
--   The Tensors construction uses the B add 1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L52-L55
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L52-L55

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.B_add_1 (w x y z v : E4) :
    B (w + v) x y z = B w x y z + B v x y z := by sorry
