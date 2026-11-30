-- Prove2me | Theorems.hex_85.hex_90.Thm_SoberonConvexBody_Tensors_exists_tau_obstruction_nonzero
-- name    : SoberonConvexBody.Tensors.exists_tau_obstruction_nonzero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:37:34.746553+00:00
-- url     : https://prove2.me/theorems/85908633-1f8f-5278-a319-5250d74884c4
-- title:
--   Tensors: exists tau obstruction nonzero
-- statement:
--   Small positive parameters remove every tensor zero on the frame locus.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Tensors.lean#L82-L126
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Tensors.lean#L82-L126

import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set

theorem SoberonConvexBody.Tensors.exists_tau_obstruction_nonzero :
    ∃ tau : Real, 0 < tau ∧
      ∀ q : Fin 4 -> E4, IsONFrame q -> obstruction tau q ≠ 0 := by sorry
