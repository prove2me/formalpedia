-- Prove2me | Theorems.hex_9e.hex_b4.Thm_SoberonConvexBody_Tensors_B_swap_13
-- name    : SoberonConvexBody.Tensors.B_swap_13
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:35:15.340133+00:00
-- url     : https://prove2.me/theorems/9eb4c3d8-9e06-5e51-95f3-fe9662c844af
-- title:
--   Tensors: B swap 13
-- statement:
--   The Tensors construction uses the B swap 13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L101-L102
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L101-L102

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

theorem SoberonConvexBody.Tensors.B_swap_13 (w x y z : E4) : B w x y z = B y x w z := by sorry
