-- Prove2me | Theorems.hex_66.hex_de.Thm_Auto_aux_caseOne_HPackage_explicit
-- name    : Auto.aux_caseOne_HPackage_explicit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:23:34.694799+00:00
-- url     : https://prove2.me/theorems/66de30f6-e772-5743-b8a2-24591a17e4aa
-- title:
--   Auto: aux case One HPackage explicit
-- statement:
--   We use the explicit six-occurrence H-package so its multiplicities agree
--   with the range-30 witness decoder.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7206-L7227
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7206-L7227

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

theorem Auto.aux_caseOne_HPackage_explicit {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) :
    aux_HKernelGaussianBound γ i (aux_hKernelGaussianMultiset γ i) := by sorry
