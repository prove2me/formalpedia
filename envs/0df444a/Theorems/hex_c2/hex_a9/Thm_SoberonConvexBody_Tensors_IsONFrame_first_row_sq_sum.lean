-- Prove2me | Theorems.hex_c2.hex_a9.Thm_SoberonConvexBody_Tensors_IsONFrame_first_row_sq_sum
-- name    : SoberonConvexBody.Tensors.IsONFrame.first_row_sq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:35:05.619355+00:00
-- url     : https://prove2.me/theorems/c2a9e4cb-d82f-5b6e-8482-2eea6e387fcc
-- title:
--   Is ONFrame: first row sq sum
-- statement:
--   The Is ONFrame construction uses the first row sq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L54-L57
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L54-L57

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

theorem SoberonConvexBody.Tensors.IsONFrame.first_row_sq_sum {q : Fin 4 -> E4} (hq : IsONFrame q) :
    (q 0 0)^2 + (q 1 0)^2 + (q 2 0)^2 + (q 3 0)^2 = 1 := by sorry
