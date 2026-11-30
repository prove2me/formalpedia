-- Prove2me | Theorems.hex_b4.hex_01.Thm_Auto_aux_measurePreserving_prismCoordinateReorder
-- name    : Auto.aux_measurePreserving_prismCoordinateReorder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:07.31391+00:00
-- url     : https://prove2.me/theorems/b4010c61-071d-40cc-bfb8-181c816068d2
-- title:
--   Auto: aux measure Preserving prism Coordinate Reorder
-- statement:
--   Haar preservation of the global prism block reordering.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1428-L1474
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1428-L1474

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

theorem Auto.aux_measurePreserving_prismCoordinateReorder (k d : ℕ) :
    MeasurePreserving (aux_prismCoordinateReorderEquiv k d) volume volume := by sorry
