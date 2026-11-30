-- Prove2me | Theorems.hex_da.hex_43.Thm_SoberonConvexBody_Tensors_IsONFrame_toIsometry_apply
-- name    : SoberonConvexBody.Tensors.IsONFrame.toIsometry_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:02:18.953638+00:00
-- url     : https://prove2.me/theorems/da434ba5-5e29-59d3-955c-a38bf2dbc5b1
-- title:
--   Is ONFrame: to Isometry apply
-- statement:
--   The Is ONFrame construction uses the to Isometry apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameBasics.lean#L31-L36
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameBasics.lean#L31-L36

import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.IsONFrame.toIsometry_apply {q : Fin 4 -> E4}
    (hq : IsONFrame q) (x : E4) :
    hq.toIsometry x = linearCombination4 q (x 0) (x 1) (x 2) (x 3) := by sorry
