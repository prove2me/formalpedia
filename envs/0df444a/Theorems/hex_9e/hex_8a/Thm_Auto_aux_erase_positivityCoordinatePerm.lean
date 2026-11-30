-- Prove2me | Theorems.hex_9e.hex_8a.Thm_Auto_aux_erase_positivityCoordinatePerm
-- name    : Auto.aux_erase_positivityCoordinatePerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:42:30.365237+00:00
-- url     : https://prove2.me/theorems/9e8a7c55-242d-4727-b73b-26ef2b2ff8d2
-- title:
--   Auto: aux erase positivity Coordinate Perm
-- statement:
--   Auxiliary preservation of the erased coordinate vector under the positivity
--   permutation.  This is why the original kernel `rho` does not need to be
--   reindexed.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9413-L9423
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9413-L9423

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

theorem Auto.aux_erase_positivityCoordinatePerm (k : ℕ) (i : Fin (k + 1))
    (x : RealVector (k + 1)) :
    eraseVector (Fin.last k) (aux_positivityCoordinatePerm k i x) = eraseVector i x := by sorry
