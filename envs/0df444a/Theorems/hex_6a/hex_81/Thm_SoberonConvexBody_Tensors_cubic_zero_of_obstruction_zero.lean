-- Prove2me | Theorems.hex_6a.hex_81.Thm_SoberonConvexBody_Tensors_cubic_zero_of_obstruction_zero
-- name    : SoberonConvexBody.Tensors.cubic_zero_of_obstruction_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:34:41.322872+00:00
-- url     : https://prove2.me/theorems/6a81cfbb-43b7-5984-9e37-9f1175d69b34
-- title:
--   Tensors: cubic zero of obstruction zero
-- statement:
--   The four stored cubic components cover every ordered distinct triple.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L77-L90
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L77-L90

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

theorem SoberonConvexBody.Tensors.cubic_zero_of_obstruction_zero (tau : Real) (q : Fin 4 -> E4)
    (hz : obstruction tau q = 0) (i j k : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    A tau (q i) (q j) (q k) = 0 := by sorry
