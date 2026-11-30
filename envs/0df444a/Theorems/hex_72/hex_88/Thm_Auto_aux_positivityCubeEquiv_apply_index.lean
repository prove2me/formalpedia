-- Prove2me | Theorems.hex_72.hex_88.Thm_Auto_aux_positivityCubeEquiv_apply_index
-- name    : Auto.aux_positivityCubeEquiv_apply_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:42:51.363118+00:00
-- url     : https://prove2.me/theorems/7288109c-b20f-476f-be8e-44e19b90d724
-- title:
--   Auto: aux positivity Cube Equiv apply index
-- statement:
--   Auxiliary pointwise formula for the cube-vertex reindexing.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9556-L9560
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9556-L9560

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

theorem Auto.aux_positivityCubeEquiv_apply_index (k : ℕ) (i : Fin (k + 1))
    (h : Fin (k + 1) → Fin 2) (j : Fin (k + 1)) :
    aux_positivityCubeEquiv k i h (aux_positivityIndexPerm k i j) = h j := by sorry
