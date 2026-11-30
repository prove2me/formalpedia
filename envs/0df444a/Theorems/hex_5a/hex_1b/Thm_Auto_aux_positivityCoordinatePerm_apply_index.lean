-- Prove2me | Theorems.hex_5a.hex_1b.Thm_Auto_aux_positivityCoordinatePerm_apply_index
-- name    : Auto.aux_positivityCoordinatePerm_apply_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:19:49.258361+00:00
-- url     : https://prove2.me/theorems/5a1b557e-cf94-5ae2-ab63-7a2ee42a938a
-- title:
--   Auto: aux positivity Coordinate Perm apply index
-- statement:
--   Auxiliary coordinate formula for `aux_positivityCoordinatePerm`; it makes the
--   permutation usable pointwise in cube corners and kernel arguments.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9400-L9406
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9400-L9406

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_positivityCoordinatePerm_apply_index (k : ℕ) (i : Fin (k + 1))
    (x : RealVector (k + 1)) (j : Fin (k + 1)) :
    aux_positivityCoordinatePerm k i x (aux_positivityIndexPerm k i j) = x j := by sorry
