-- Prove2me | Theorems.hex_63.hex_a1.Thm_Auto_aux_positivityFullCoordinatePerm_apply_index
-- name    : Auto.aux_positivityFullCoordinatePerm_apply_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:42:33.308393+00:00
-- url     : https://prove2.me/theorems/63a1986a-70cd-4b81-8344-8496deb9ddf2
-- title:
--   Auto: aux positivity Full Coordinate Perm apply index
-- statement:
--   Auxiliary pointwise formula for the ambient positivity permutation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9485-L9493
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9485-L9493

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

theorem Auto.aux_positivityFullCoordinatePerm_apply_index (n k : ℕ) (hkn : k + 1 ≤ n)
    (i : Fin (k + 1)) (x : RealVector n) (j : Fin n) :
    aux_positivityFullCoordinatePerm n k hkn i x
      (aux_positivityFullIndexPerm n k hkn i j) = x j := by sorry
