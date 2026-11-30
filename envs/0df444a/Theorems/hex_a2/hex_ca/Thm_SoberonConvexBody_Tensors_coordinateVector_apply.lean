-- Prove2me | Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
-- name    : SoberonConvexBody.Tensors.coordinateVector_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:27.677668+00:00
-- url     : https://prove2.me/theorems/a2cab7cd-ef5e-52e3-8023-ef18a0408e07
-- title:
--   Tensors: coordinate Vector apply
-- statement:
--   The Tensors construction uses the coordinate Vector apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L22-L24
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L22-L24

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set

theorem SoberonConvexBody.Tensors.coordinateVector_apply (i j : Fin 4) :
    coordinateVector i j = if j = i then (1 : Real) else 0 := by sorry
