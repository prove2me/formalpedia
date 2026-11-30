-- Prove2me | Theorems.hex_bd.hex_74.Thm_Auto_aux_caseOne_integral_multiset_sum
-- name    : Auto.aux_caseOne_integral_multiset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:20:51.055283+00:00
-- url     : https://prove2.me/theorems/bd745bea-fd37-5699-9543-374eda9aea3a
-- title:
--   Auto: aux case One integral multiset sum
-- statement:
--   Integration commutes with the finite multiset sum used by the H package.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7021-L7034
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7021-L7034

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

theorem Auto.aux_caseOne_integral_multiset_sum {α : Type*} (P : Multiset α)
    (g : α → ℝ → ℝ) (hg : ∀ q ∈ P, Integrable (g q)) :
    (∫ x : ℝ, (P.map fun q => g q x).sum) =
      (P.map fun q => ∫ x : ℝ, g q x).sum := by sorry
