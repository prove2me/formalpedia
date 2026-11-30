-- Prove2me | Theorems.hex_71.hex_ca.Thm_Auto_aux_measurePreserving_doublyCancellativeRawPairingShear
-- name    : Auto.aux_measurePreserving_doublyCancellativeRawPairingShear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:52.267184+00:00
-- url     : https://prove2.me/theorems/71ca0c1b-1eb9-5ed4-bfe8-bcfc61974c90
-- title:
--   Auto: aux measure Preserving doubly Cancellative Raw Pairing Shear
-- statement:
--   The raw pairing shear is Haar preserving.  This is the change of variables
--   which converts the inner singly-cancellative kernel fibre into the second
--   bracketed scalar integral in the doubly-cancellative argument.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8191-L8236
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8191-L8236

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

theorem Auto.aux_measurePreserving_doublyCancellativeRawPairingShear (k : ℕ) :
    MeasurePreserving (aux_doublyCancellativeRawPairingShear k) volume volume := by sorry
