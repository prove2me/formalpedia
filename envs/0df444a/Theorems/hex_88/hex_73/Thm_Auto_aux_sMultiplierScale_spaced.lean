-- Prove2me | Theorems.hex_88.hex_73.Thm_Auto_aux_sMultiplierScale_spaced
-- name    : Auto.aux_sMultiplierScale_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:37:30.940532+00:00
-- url     : https://prove2.me/theorems/8873221a-a949-5cde-8520-aff454694f6d
-- title:
--   Auto: aux s Multiplier Scale spaced
-- statement:
--   This auxiliary fact verifies the spacedness required to use the diagonal-square-root
--   estimate for the uniformly packaged scale sequence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L896-L903
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L896-L903

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_sMultiplierScale_spaced {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) : SpacedSequence (aux_sMultiplierScale γ i) := by sorry
