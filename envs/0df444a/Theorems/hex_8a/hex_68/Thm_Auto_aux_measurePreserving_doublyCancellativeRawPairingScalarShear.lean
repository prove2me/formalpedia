-- Prove2me | Theorems.hex_8a.hex_68.Thm_Auto_aux_measurePreserving_doublyCancellativeRawPairingScalarShear
-- name    : Auto.aux_measurePreserving_doublyCancellativeRawPairingScalarShear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:28.635429+00:00
-- url     : https://prove2.me/theorems/8a68e3e1-ade6-4874-bc25-b4f7bfc964dd
-- title:
--   Auto: aux measure Preserving doubly Cancellative Raw Pairing Scalar Shear
-- statement:
--   Haar preservation of the determinant-one scalar shear used in the raw
--   doubly-cancellative pairing rearrangement.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8140-L8154
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8140-L8154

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

theorem Auto.aux_measurePreserving_doublyCancellativeRawPairingScalarShear :
    MeasurePreserving aux_doublyCancellativeRawPairingScalarShear volume volume := by sorry
