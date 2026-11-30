-- Prove2me | Theorems.hex_8a.hex_b8.Thm_Auto_aux_measurePreserving_oldPrismTailEquiv
-- name    : Auto.aux_measurePreserving_oldPrismTailEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:03.12934+00:00
-- url     : https://prove2.me/theorems/8ab8d604-1cb0-4b88-a1e5-53de96752723
-- title:
--   Auto: aux measure Preserving old Prism Tail Equiv
-- statement:
--   Auxiliary Haar preservation of `aux_oldPrismTailEquiv`, used by
--   `aux_measurePreserving_singlyCancellativeA2SourceSquareReorder`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5648-L5651
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5648-L5651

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

theorem Auto.aux_measurePreserving_oldPrismTailEquiv (k d : ℕ) :
    MeasurePreserving (aux_oldPrismTailEquiv k d) volume volume := by sorry
