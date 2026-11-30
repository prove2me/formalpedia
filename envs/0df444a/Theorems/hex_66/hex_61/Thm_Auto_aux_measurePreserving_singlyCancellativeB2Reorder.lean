-- Prove2me | Theorems.hex_66.hex_61.Thm_Auto_aux_measurePreserving_singlyCancellativeB2Reorder
-- name    : Auto.aux_measurePreserving_singlyCancellativeB2Reorder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:48:12.617583+00:00
-- url     : https://prove2.me/theorems/6661d793-de71-491f-b5d4-062a0edff773
-- title:
--   Auto: aux measure Preserving singly Cancellative B2 Reorder
-- statement:
--   Haar preservation of the B² Fubini reordering.  This justifies the first
--   integral reordering in `aux_singlyCancellativeB2Original_eq_cubeForm`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4330-L4352
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4330-L4352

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

theorem Auto.aux_measurePreserving_singlyCancellativeB2Reorder (k d : ℕ) :
    MeasurePreserving (aux_singlyCancellativeB2Reorder k d) volume volume := by sorry
