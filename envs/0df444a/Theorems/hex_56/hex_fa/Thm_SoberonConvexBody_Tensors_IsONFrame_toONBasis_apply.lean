-- Prove2me | Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
-- name    : SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:02:14.214762+00:00
-- url     : https://prove2.me/theorems/56fa0293-88a4-5329-b6e9-1920549605cb
-- title:
--   Is ONFrame: to ONBasis apply
-- statement:
--   The Is ONFrame construction uses the to ONBasis apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameBasics.lean#L23-L25
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameBasics.lean#L23-L25

import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply {q : Fin 4 -> E4}
    (hq : IsONFrame q) (i : Fin 4) : hq.toONBasis i = q i := by sorry
