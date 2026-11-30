-- Prove2me | Theorems.hex_68.hex_be.Thm_Auto_aux_measurePreserving_singlyCancellativeBaseChangeGeneral
-- name    : Auto.aux_measurePreserving_singlyCancellativeBaseChangeGeneral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:23:18.725878+00:00
-- url     : https://prove2.me/theorems/68bec156-467e-499a-afe1-4d89d0102b71
-- title:
--   Auto: aux measure Preserving singly Cancellative Base Change General
-- statement:
--   The general base coordinate substitution is Haar preserving.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3689-L3730
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3689-L3730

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

theorem Auto.aux_measurePreserving_singlyCancellativeBaseChangeGeneral (n k : ℕ) :
    MeasurePreserving (aux_singlyCancellativeBaseChangeGeneral n k) volume volume := by sorry
