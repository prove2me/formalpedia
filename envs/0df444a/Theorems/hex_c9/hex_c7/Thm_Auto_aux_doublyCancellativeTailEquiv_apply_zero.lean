-- Prove2me | Theorems.hex_c9.hex_c7.Thm_Auto_aux_doublyCancellativeTailEquiv_apply_zero
-- name    : Auto.aux_doublyCancellativeTailEquiv_apply_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:49.82546+00:00
-- url     : https://prove2.me/theorems/c9c7ee02-2955-5074-9a84-83c195e48bc9
-- title:
--   Auto: aux doubly Cancellative Tail Equiv apply zero
-- statement:
--   Auxiliary coordinate formula for the tail reindexing in
--   `aux_doublyCancellativeCSPairingSwap`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7657-L7675
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7657-L7675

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

theorem Auto.aux_doublyCancellativeTailEquiv_apply_zero (k : ℕ)
    (z : RealVector (k + 1 + 1 - (k + 1))) :
    aux_doublyCancellativeTailEquiv k z 0 = coordinateSum z := by sorry
