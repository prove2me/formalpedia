-- Prove2me | Theorems.hex_51.hex_c1.Thm_SoberonConvexBody_Tensors_obstruction_ne_zero_in_zeroNeighborhood
-- name    : SoberonConvexBody.Tensors.obstruction_ne_zero_in_zeroNeighborhood
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:36:27.581313+00:00
-- url     : https://prove2.me/theorems/51c1c0c2-74bc-5a25-b994-e87f070a63b2
-- title:
--   Tensors: obstruction ne zero in zero Neighborhood
-- statement:
--   The Tensors construction uses the obstruction ne zero in zero Neighborhood property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Tensors.lean#L36-L43
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Tensors.lean#L36-L43

import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set

theorem SoberonConvexBody.Tensors.obstruction_ne_zero_in_zeroNeighborhood (tau : Real) (q : Fin 4 -> E4)
    (ht : 0 < tau) (ht' : tau < 1 / 4) (hq : q ∈ tensorZeroNeighborhood) :
    obstruction tau q ≠ 0 := by sorry
