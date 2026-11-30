-- Prove2me | Theorems.hex_a4.hex_3a.Thm_SoberonConvexBody_Tensors_B_swap_12
-- name    : SoberonConvexBody.Tensors.B_swap_12
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:47.795121+00:00
-- url     : https://prove2.me/theorems/a43adea5-0f89-5fba-aa18-b7afa7be95b9
-- title:
--   Tensors: B swap 12
-- statement:
--   The Tensors construction uses the B swap 12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L92-L95
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L92-L95

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.B_swap_12 (w x y z : E4) :
    B w x y z = B x w y z := by sorry
