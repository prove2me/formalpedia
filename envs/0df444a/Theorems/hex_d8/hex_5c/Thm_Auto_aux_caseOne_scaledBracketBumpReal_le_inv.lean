-- Prove2me | Theorems.hex_d8.hex_5c.Thm_Auto_aux_caseOne_scaledBracketBumpReal_le_inv
-- name    : Auto.aux_caseOne_scaledBracketBumpReal_le_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:11:48.552133+00:00
-- url     : https://prove2.me/theorems/d85c0814-9432-533a-9309-5a8dd12fb0ba
-- title:
--   Auto: aux case One scaled Bracket Bump Real le inv
-- statement:
--   Every nonnegative-exponent real bracket bump is bounded by the reciprocal scale.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3247-L3256
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3247-L3256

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

theorem Auto.aux_caseOne_scaledBracketBumpReal_le_inv (N s x : ℝ) (hN : 0 ≤ N) (hs : 0 < s) :
    scaledBracketBumpReal N s x ≤ s⁻¹ := by sorry
