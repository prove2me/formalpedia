-- Prove2me | Theorems.hex_96.hex_a4.Thm_SoberonConvexBody_Tensors_A_add_3
-- name    : SoberonConvexBody.Tensors.A_add_3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:10.136595+00:00
-- url     : https://prove2.me/theorems/96a4685f-a386-5313-862a-411570ebb198
-- title:
--   Tensors: A add 3
-- statement:
--   The Tensors construction uses the A add 3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L32-L35
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L32-L35

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.A_add_3 (tau : Real) (x y z v : E4) :
    A tau x y (z + v) = A tau x y z + A tau x y v := by sorry
