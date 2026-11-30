-- Prove2me | Theorems.hex_90.hex_36.Thm_SoberonConvexBody_Tensors_B_smul_2
-- name    : SoberonConvexBody.Tensors.B_smul_2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:39.839738+00:00
-- url     : https://prove2.me/theorems/903683f0-a3d0-5e74-92cb-a05bfba0659f
-- title:
--   Tensors: B smul 2
-- statement:
--   The Tensors construction uses the B smul 2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L67-L70
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L67-L70

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.B_smul_2 (a : Real) (w x y z : E4) :
    B w (a • x) y z = a * B w x y z := by sorry
