-- Prove2me | Theorems.hex_bc.hex_ad.Thm_SoberonConvexBody_Tensors_continuous_obstruction
-- name    : SoberonConvexBody.Tensors.continuous_obstruction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:36:06.669132+00:00
-- url     : https://prove2.me/theorems/bcadc3ad-ed7e-547e-8d3a-ef4e61c7442d
-- title:
--   Tensors: continuous obstruction
-- statement:
--   The Tensors construction uses the continuous obstruction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Tensors.lean#L64-L66
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Tensors.lean#L64-L66

import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set

theorem SoberonConvexBody.Tensors.continuous_obstruction (tau : Real) : Continuous (obstruction tau) := by sorry
