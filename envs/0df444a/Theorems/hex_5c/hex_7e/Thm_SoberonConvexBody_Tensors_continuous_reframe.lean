-- Prove2me | Theorems.hex_5c.hex_7e.Thm_SoberonConvexBody_Tensors_continuous_reframe
-- name    : SoberonConvexBody.Tensors.continuous_reframe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:35:43.955359+00:00
-- url     : https://prove2.me/theorems/5c7ec002-38b4-5cb4-bc02-1705055c274a
-- title:
--   Tensors: continuous reframe
-- statement:
--   The Tensors construction uses the continuous reframe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L150-L153
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L150-L153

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

theorem SoberonConvexBody.Tensors.continuous_reframe (p : Equiv.Perm (Fin 4)) (s : Fin 4 -> Real) :
    Continuous (reframe p s) := by sorry
