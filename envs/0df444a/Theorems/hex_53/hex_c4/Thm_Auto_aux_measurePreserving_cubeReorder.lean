-- Prove2me | Theorems.hex_53.hex_c4.Thm_Auto_aux_measurePreserving_cubeReorder
-- name    : Auto.aux_measurePreserving_cubeReorder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:22.550977+00:00
-- url     : https://prove2.me/theorems/53c4c109-a127-4f2f-af05-27186a326254
-- title:
--   Auto: aux measure Preserving cube Reorder
-- statement:
--   Haar preservation of the three-factor cube Fubini rearrangement.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L497-L523
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L497-L523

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

theorem Auto.aux_measurePreserving_cubeReorder (d r : ℕ) :
    MeasurePreserving (aux_cubeReorderEquiv d r) volume volume := by sorry
