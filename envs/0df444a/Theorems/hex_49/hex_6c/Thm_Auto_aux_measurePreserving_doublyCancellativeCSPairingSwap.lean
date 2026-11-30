-- Prove2me | Theorems.hex_49.hex_6c.Thm_Auto_aux_measurePreserving_doublyCancellativeCSPairingSwap
-- name    : Auto.aux_measurePreserving_doublyCancellativeCSPairingSwap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:55:27.061397+00:00
-- url     : https://prove2.me/theorems/496c5c6d-ede1-5e3d-b98e-0594f7f58445
-- title:
--   Auto: aux measure Preserving doubly Cancellative CSPairing Swap
-- statement:
--   Haar preservation of `aux_doublyCancellativeCSPairingSwap`, used to transport
--   the B-square in `aux_doublyCancellativeCSRawB2_eq_liftPrism`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7717-L7747
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7717-L7747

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

theorem Auto.aux_measurePreserving_doublyCancellativeCSPairingSwap (k : ℕ) :
    MeasurePreserving (aux_doublyCancellativeCSPairingSwap k) volume volume := by sorry
