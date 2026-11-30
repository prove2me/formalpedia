-- Prove2me | Theorems.hex_9e.hex_b2.Thm_Auto_aux_doublyCancellativeRawPairingTailScalarEquiv_apply
-- name    : Auto.aux_doublyCancellativeRawPairingTailScalarEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:30:29.583478+00:00
-- url     : https://prove2.me/theorems/9eb225ae-e183-5750-8861-9791a0bc7a03
-- title:
--   Auto: aux doubly Cancellative Raw Pairing Tail Scalar Equiv apply
-- statement:
--   Coordinate formula for the scalarization of the final one-dimensional tail.
--   It is used to make the raw pairing shear literal.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8085-L8093
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8085-L8093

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

theorem Auto.aux_doublyCancellativeRawPairingTailScalarEquiv_apply (k : ℕ)
    (x : RealVector (k + 1 + 1 - (k + 1))) :
    aux_doublyCancellativeRawPairingTailScalarEquiv k x = x ⟨0, by omega⟩ := by sorry
