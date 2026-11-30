-- Prove2me | Theorems.hex_7f.hex_62.Thm_SoberonConvexBody_Tensors_continuous_tensorPerturbation
-- name    : SoberonConvexBody.Tensors.continuous_tensorPerturbation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:36:31.535316+00:00
-- url     : https://prove2.me/theorems/7f6253c7-8894-55f2-85ab-1926430d7dd1
-- title:
--   Tensors: continuous tensor Perturbation
-- statement:
--   The Tensors construction uses the continuous tensor Perturbation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Tensors.lean#L71-L72
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Tensors.lean#L71-L72

import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set

theorem SoberonConvexBody.Tensors.continuous_tensorPerturbation : Continuous tensorPerturbation := by sorry
