-- Prove2me | Theorems.hex_4e.hex_f5.Thm_SoberonConvexBody_Tensors_B_swap_23
-- name    : SoberonConvexBody.Tensors.B_swap_23
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:52.5849+00:00
-- url     : https://prove2.me/theorems/4ef578c4-9a23-550b-ae13-c18fbd9e5de6
-- title:
--   Tensors: B swap 23
-- statement:
--   The Tensors construction uses the B swap 23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L97-L100
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L97-L100

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.B_swap_23 (w x y z : E4) :
    B w x y z = B w y x z := by sorry
