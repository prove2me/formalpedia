-- Prove2me | Theorems.hex_92.hex_39.Thm_SoberonConvexBody_Tensors_IsONFrame_inner_toIsometry
-- name    : SoberonConvexBody.Tensors.IsONFrame.inner_toIsometry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:02:16.017961+00:00
-- url     : https://prove2.me/theorems/92398a3f-ec0f-5f0d-8c8f-4d6b39bc8518
-- title:
--   Is ONFrame: inner to Isometry
-- statement:
--   The Is ONFrame construction uses the inner to Isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameBasics.lean#L38-L44
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameBasics.lean#L38-L44

import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.IsONFrame.inner_toIsometry {q : Fin 4 -> E4}
    (hq : IsONFrame q) (x : E4) (i : Fin 4) :
    inner Real (hq.toIsometry x) (q i) = x i := by sorry
