-- Prove2me | Theorems.hex_9e.hex_a3.Thm_SoberonConvexBody_Tensors_A_swap_23
-- name    : SoberonConvexBody.Tensors.A_swap_23
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:24.322808+00:00
-- url     : https://prove2.me/theorems/9ea3e28e-814b-5bb1-8baa-fd943490b635
-- title:
--   Tensors: A swap 23
-- statement:
--   The Tensors construction uses the A swap 23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L47-L50
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L47-L50

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.A_swap_23 (tau : Real) (x y z : E4) :
    A tau x y z = A tau x z y := by sorry
