-- Prove2me | Theorems.hex_c0.hex_91.Thm_SoberonConvexBody_Tensors_zero_mem_tensorZeroNeighborhood
-- name    : SoberonConvexBody.Tensors.zero_mem_tensorZeroNeighborhood
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:36:40.391126+00:00
-- url     : https://prove2.me/theorems/c091e63d-5407-4993-9437-8d039f927588
-- title:
--   Tensors: zero mem tensor Zero Neighborhood
-- statement:
--   The Tensors construction uses the zero mem tensor Zero Neighborhood property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Tensors.lean#L27-L34
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Tensors.lean#L27-L34

import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set

theorem SoberonConvexBody.Tensors.zero_mem_tensorZeroNeighborhood (q : Fin 4 -> E4)
    (hq : IsONFrame q) (hz : obstruction 0 q = 0) : q ∈ tensorZeroNeighborhood := by sorry
