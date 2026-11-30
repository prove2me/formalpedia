-- Prove2me | Theorems.hex_ab.hex_a3.Thm_SoberonConvexBody_Tensors_B_smul_1
-- name    : SoberonConvexBody.Tensors.B_smul_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:30.270691+00:00
-- url     : https://prove2.me/theorems/aba35ca6-e910-51f2-bebb-72a7bcf94152
-- title:
--   Tensors: B smul 1
-- statement:
--   The Tensors construction uses the B smul 1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L57-L60
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L57-L60

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.B_smul_1 (a : Real) (w x y z : E4) :
    B (a • w) x y z = a * B w x y z := by sorry
