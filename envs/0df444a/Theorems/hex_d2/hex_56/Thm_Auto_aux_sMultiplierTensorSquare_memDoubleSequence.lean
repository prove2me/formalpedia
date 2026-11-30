-- Prove2me | Theorems.hex_d2.hex_56.Thm_Auto_aux_sMultiplierTensorSquare_memDoubleSequence
-- name    : Auto.aux_sMultiplierTensorSquare_memDoubleSequence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:20:01.883199+00:00
-- url     : https://prove2.me/theorems/d256cd4b-13e7-54d0-99d0-a5abd938b79c
-- title:
--   Auto: aux s Multiplier Tensor Square mem Double Sequence
-- statement:
--   The tensor square of the square-root multiplier is a double sequence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L34-L38
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L34-L38

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section

theorem Auto.aux_sMultiplierTensorSquare_memDoubleSequence {n : ℕ}
    (γ : GeometricParameters n) :
    MemDoubleSequence γ.k (aux_sMultiplierTensorSquare γ) := by sorry
