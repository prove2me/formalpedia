-- Prove2me | Theorems.hex_7d.hex_ed.Thm_SoberonConvexBody_Tensors_zero_columns_are_coordinates
-- name    : SoberonConvexBody.Tensors.zero_columns_are_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:35:30.459132+00:00
-- url     : https://prove2.me/theorems/7ded2ea7-cdea-592b-842b-97b84bc42ca2
-- title:
--   Tensors: zero columns are coordinates
-- statement:
--   All columns of an unperturbed zero are signed coordinate vectors.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L457-L503
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L457-L503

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

theorem SoberonConvexBody.Tensors.zero_columns_are_coordinates (q : Fin 4 -> E4) (hq : IsONFrame q)
    (hz : obstruction 0 q = 0) :
    forall i : Fin 4, ∃ k : Fin 4,
      q i = q i k • coordinateVector k ∧ (q i k)^2 = 1 := by sorry
