-- Prove2me | Theorems.hex_60.hex_67.Thm_Auto_aux_caseOne_scaledBracketBump_two_sqrt_eq_threeHalves
-- name    : Auto.aux_caseOne_scaledBracketBump_two_sqrt_eq_threeHalves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:35:29.763647+00:00
-- url     : https://prove2.me/theorems/606778d7-9a0a-40ec-8d75-b552151db30e
-- title:
--   Auto: aux case One scaled Bracket Bump two sqrt eq three Halves
-- statement:
--   Scratch: multiplying a second-order bracket bump by the square-root loss converts it
--   exactly to the real exponent `3/2` used by the two-bump estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3001-L3030
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3001-L3030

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

theorem Auto.aux_caseOne_scaledBracketBump_two_sqrt_eq_threeHalves (t x : ℝ) (ht : 0 < t) :
    Real.rpow (1 + t⁻¹ * |x|) (1 / 2 : ℝ) * scaledBracketBump 2 t x =
      scaledBracketBumpReal (3 / 2 : ℝ) t x := by sorry
