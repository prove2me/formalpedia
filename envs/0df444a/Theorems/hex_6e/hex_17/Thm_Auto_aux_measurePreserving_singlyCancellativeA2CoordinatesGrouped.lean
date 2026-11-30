-- Prove2me | Theorems.hex_6e.hex_17.Thm_Auto_aux_measurePreserving_singlyCancellativeA2CoordinatesGrouped
-- name    : Auto.aux_measurePreserving_singlyCancellativeA2CoordinatesGrouped
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:45.138723+00:00
-- url     : https://prove2.me/theorems/6e1720f6-1aef-4d59-a5f2-294929249cf3
-- title:
--   Auto: aux measure Preserving singly Cancellative A2 Coordinates Grouped
-- statement:
--   The grouped A² map preserves Haar measure.  This packages the scalar
--   reflection, Fubini reassociation, and two final-coordinate insertions used to
--   identify the A² factor in `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5165-L5205
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5165-L5205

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

theorem Auto.aux_measurePreserving_singlyCancellativeA2CoordinatesGrouped (k d : ℕ) :
    MeasurePreserving (aux_singlyCancellativeA2CoordinatesGrouped k d) volume volume := by sorry
