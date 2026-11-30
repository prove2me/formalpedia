-- Prove2me | Theorems.hex_9f.hex_f3.Thm_Auto_aux_caseOne_multiset_sum_le_scaled
-- name    : Auto.aux_caseOne_multiset_sum_le_scaled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:21:31.225389+00:00
-- url     : https://prove2.me/theorems/9ff39cab-b3a9-5e46-8fb6-a66794d78ae7
-- title:
--   Auto: aux case One multiset sum le scaled
-- statement:
--   Sum occurrence bounds while preserving every multiplicity of the H package.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7077-L7090
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7077-L7090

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

theorem Auto.aux_caseOne_multiset_sum_le_scaled {α : Type*} (P : Multiset α)
    (f g : α → ℝ) (D : ℝ) (h : ∀ q ∈ P, f q ≤ D * g q) :
    (P.map f).sum ≤ D * (P.map g).sum := by sorry
