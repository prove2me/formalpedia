-- Prove2me | Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
-- name    : SoberonConvexBody.Tensors.inner_coordinateVector_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:34:33.033817+00:00
-- url     : https://prove2.me/theorems/6526b0bb-6407-500e-8e33-68728373da25
-- title:
--   Tensors: inner coordinate Vector right
-- statement:
--   The Tensors construction uses the inner coordinate Vector right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L32-L34
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L32-L34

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

theorem SoberonConvexBody.Tensors.inner_coordinateVector_right (x : E4) (i : Fin 4) :
    inner Real x (coordinateVector i) = x i := by sorry
