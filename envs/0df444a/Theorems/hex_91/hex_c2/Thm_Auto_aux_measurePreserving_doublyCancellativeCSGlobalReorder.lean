-- Prove2me | Theorems.hex_91.hex_c2.Thm_Auto_aux_measurePreserving_doublyCancellativeCSGlobalReorder
-- name    : Auto.aux_measurePreserving_doublyCancellativeCSGlobalReorder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:10.886199+00:00
-- url     : https://prove2.me/theorems/91c27fc3-1636-4757-8ff3-ad8752270ba3
-- title:
--   Auto: aux measure Preserving doubly Cancellative CSGlobal Reorder
-- statement:
--   Haar preservation of `aux_doublyCancellativeCSGlobalReorder`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7170-L7191
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7170-L7191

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

theorem Auto.aux_measurePreserving_doublyCancellativeCSGlobalReorder
    (n k : ℕ) :
    MeasurePreserving (aux_doublyCancellativeCSGlobalReorder n k) volume volume := by sorry
