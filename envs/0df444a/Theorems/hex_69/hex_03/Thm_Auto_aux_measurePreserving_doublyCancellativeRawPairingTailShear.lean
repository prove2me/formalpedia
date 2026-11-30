-- Prove2me | Theorems.hex_69.hex_03.Thm_Auto_aux_measurePreserving_doublyCancellativeRawPairingTailShear
-- name    : Auto.aux_measurePreserving_doublyCancellativeRawPairingTailShear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:30:50.820479+00:00
-- url     : https://prove2.me/theorems/69031d06-bc68-4a0d-857d-1af851d8a427
-- title:
--   Auto: aux measure Preserving doubly Cancellative Raw Pairing Tail Shear
-- statement:
--   Haar preservation of the scalar-tail shear used by
--   `aux_doublyCancellativeRawPairingShear`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8160-L8184
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8160-L8184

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

theorem Auto.aux_measurePreserving_doublyCancellativeRawPairingTailShear
    (k : ℕ) :
    MeasurePreserving (aux_doublyCancellativeRawPairingTailShear k)
      volume volume := by sorry
