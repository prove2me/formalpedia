-- Prove2me | Theorems.hex_7c.hex_f9.Thm_SoberonConvexBody_Tensors_isONFrame_coordinateVector
-- name    : SoberonConvexBody.Tensors.isONFrame_coordinateVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:35:04.328134+00:00
-- url     : https://prove2.me/theorems/7cf9d439-0185-52d5-9ea1-137912131783
-- title:
--   Tensors: is ONFrame coordinate Vector
-- statement:
--   The Tensors construction uses the is ONFrame coordinate Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L47-L49
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L47-L49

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

theorem SoberonConvexBody.Tensors.isONFrame_coordinateVector : IsONFrame coordinateVector := by sorry
