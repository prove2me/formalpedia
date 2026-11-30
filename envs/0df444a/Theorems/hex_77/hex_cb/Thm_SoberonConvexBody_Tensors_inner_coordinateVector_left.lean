-- Prove2me | Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
-- name    : SoberonConvexBody.Tensors.inner_coordinateVector_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:34:33.151651+00:00
-- url     : https://prove2.me/theorems/77cb9725-769a-56b6-9ac0-ca1b75409c18
-- title:
--   Tensors: inner coordinate Vector left
-- statement:
--   The Tensors construction uses the inner coordinate Vector left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L28-L30
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L28-L30

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem SoberonConvexBody.Tensors.inner_coordinateVector_left (i : Fin 4) (x : E4) :
    inner Real (coordinateVector i) x = x i := by sorry
