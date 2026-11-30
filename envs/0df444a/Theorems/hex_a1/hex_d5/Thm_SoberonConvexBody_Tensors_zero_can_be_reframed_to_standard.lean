-- Prove2me | Theorems.hex_a1.hex_d5.Thm_SoberonConvexBody_Tensors_zero_can_be_reframed_to_standard
-- name    : SoberonConvexBody.Tensors.zero_can_be_reframed_to_standard
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:36:01.457929+00:00
-- url     : https://prove2.me/theorems/a1d57749-d23b-5e15-a461-41fe0bceb5e3
-- title:
--   Tensors: zero can be reframed to standard
-- statement:
--   The coordinate supports form a permutation. Applying its inverse and
--   rescaling by the signs sends the original zero exactly to the identity.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L507-L548
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L507-L548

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

theorem SoberonConvexBody.Tensors.zero_can_be_reframed_to_standard (q : Fin 4 -> E4) (hq : IsONFrame q)
    (hz : obstruction 0 q = 0) :
    ∃ p : Equiv.Perm (Fin 4), ∃ s : Fin 4 -> Real,
      (forall i, (s i)^2 = 1) ∧ reframe p s q = standardFrame := by sorry
