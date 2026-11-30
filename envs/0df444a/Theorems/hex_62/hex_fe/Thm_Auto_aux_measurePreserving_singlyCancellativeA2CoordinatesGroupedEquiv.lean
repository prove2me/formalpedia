-- Prove2me | Theorems.hex_62.hex_fe.Thm_Auto_aux_measurePreserving_singlyCancellativeA2CoordinatesGroupedEquiv
-- name    : Auto.aux_measurePreserving_singlyCancellativeA2CoordinatesGroupedEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:28:19.033084+00:00
-- url     : https://prove2.me/theorems/62fe0a51-12f7-53bb-aeb3-5ed856bd47c4
-- title:
--   Auto: aux measure Preserving singly Cancellative A2 Coordinates Grouped Equiv
-- statement:
--   Haar preservation of the full grouped A² coordinate equivalence.  It is the
--   change-of-variables input for
--   `aux_singlyCancellativeA2_integral_cornerProduct`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5246-L5249
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5246-L5249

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

theorem Auto.aux_measurePreserving_singlyCancellativeA2CoordinatesGroupedEquiv (k d : ℕ) :
    MeasurePreserving (aux_singlyCancellativeA2CoordinatesGroupedEquiv k d) volume volume := by sorry
