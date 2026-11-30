-- Prove2me | Theorems.hex_cf.hex_b7.Thm_Auto_aux_positivityIndexPerm_apply_self
-- name    : Auto.aux_positivityIndexPerm_apply_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:42:19.116289+00:00
-- url     : https://prove2.me/theorems/cfb76e9a-ea0e-433e-8282-300e96f47a48
-- title:
--   Auto: aux positivity Index Perm apply self
-- statement:
--   Auxiliary formula saying that `aux_positivityIndexPerm` sends `i` to the last index.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9374-L9376
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9374-L9376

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

theorem Auto.aux_positivityIndexPerm_apply_self (k : ℕ) (i : Fin (k + 1)) :
    aux_positivityIndexPerm k i i = Fin.last k := by sorry
