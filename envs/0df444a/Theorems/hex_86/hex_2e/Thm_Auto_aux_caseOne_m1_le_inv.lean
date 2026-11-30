-- Prove2me | Theorems.hex_86.hex_2e.Thm_Auto_aux_caseOne_m1_le_inv
-- name    : Auto.aux_caseOne_m1_le_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:08:38.885154+00:00
-- url     : https://prove2.me/theorems/862e4e7a-94f4-5cda-ba93-f71595d77fb8
-- title:
--   Auto: aux case One m1 le inv
-- statement:
--   The Auto construction uses the aux case One m1 le inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6193-L6202
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6193-L6202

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

theorem Auto.aux_caseOne_m1_le_inv (N s x : ℝ) (hN : 0 ≤ N) (hs : 0 < s) :
    scaledBracketBumpReal N s x ≤ s⁻¹ := by sorry
