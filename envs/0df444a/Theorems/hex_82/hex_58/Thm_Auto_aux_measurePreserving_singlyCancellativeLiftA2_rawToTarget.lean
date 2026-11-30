-- Prove2me | Theorems.hex_82.hex_58.Thm_Auto_aux_measurePreserving_singlyCancellativeLiftA2_rawToTarget
-- name    : Auto.aux_measurePreserving_singlyCancellativeLiftA2_rawToTarget
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:26.810442+00:00
-- url     : https://prove2.me/theorems/8258f516-dc16-5311-acaa-bd44caf4ac73
-- title:
--   Auto: aux measure Preserving singly Cancellative Lift A2 raw To Target
-- statement:
--   Auxiliary Haar-measure-preserving raw-to-target coordinate change for the
--   lifted A² calculation in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.
--   It is used by `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6327-L6361
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6327-L6361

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

theorem Auto.aux_measurePreserving_singlyCancellativeLiftA2_rawToTarget (k d : ℕ) :
    MeasurePreserving (aux_singlyCancellativeLiftA2_rawToTarget k d) volume volume := by sorry
