-- Prove2me | Theorems.hex_af.hex_50.Thm_SoberonConvexBody_Tensors_unique_active_column
-- name    : SoberonConvexBody.Tensors.unique_active_column
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:35:44.686465+00:00
-- url     : https://prove2.me/theorems/af50bb6f-264d-4908-b70a-0b94ccaaa722
-- title:
--   Tensors: unique active column
-- statement:
--   The unique active column is a signed copy of e0.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L436-L454
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L436-L454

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

theorem SoberonConvexBody.Tensors.unique_active_column (q : Fin 4 -> E4) (hq : IsONFrame q)
    (j : Fin 4) (hinactive : forall i, i ≠ j -> q i 0 = 0) :
    q j = q j 0 • coordinateVector 0 ∧ (q j 0)^2 = 1 := by sorry
