-- Prove2me | Theorems.hex_68.hex_76.Thm_Auto_aux_doublyCancellativeCSPairingScalarSwap_apply
-- name    : Auto.aux_doublyCancellativeCSPairingScalarSwap_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:48.363486+00:00
-- url     : https://prove2.me/theorems/6876315a-5ff7-5f7a-8b24-4bd384808947
-- title:
--   Auto: aux doubly Cancellative CSPairing Scalar Swap apply
-- statement:
--   Auxiliary coordinate formula for `aux_doublyCancellativeCSPairingScalarSwap`.
--   It is used to identify the B-factor with the swapped A-factor in
--   `doublyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7587-L7608
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7587-L7608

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

theorem Auto.aux_doublyCancellativeCSPairingScalarSwap_apply (k : ℕ)
    (y : RealVector (k + 1) × RealVector (k + 1)) (t : ℝ) (x : RealVector 1) :
    aux_doublyCancellativeCSPairingScalarSwap k (y, (t, x)) =
      (y, (x 0, fun _ => t)) := by sorry
