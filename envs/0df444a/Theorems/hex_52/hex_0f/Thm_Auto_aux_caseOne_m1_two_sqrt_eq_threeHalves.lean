-- Prove2me | Theorems.hex_52.hex_0f.Thm_Auto_aux_caseOne_m1_two_sqrt_eq_threeHalves
-- name    : Auto.aux_caseOne_m1_two_sqrt_eq_threeHalves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:13:41.885039+00:00
-- url     : https://prove2.me/theorems/520f7f81-1268-5795-8152-008626cfbc93
-- title:
--   Auto: aux case One m1 two sqrt eq three Halves
-- statement:
--   The square-root loss converts the second-order H bump into the `3/2` bump
--   needed by the M₁ integral theorem.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6457-L6486
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6457-L6486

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

theorem Auto.aux_caseOne_m1_two_sqrt_eq_threeHalves (t x : ℝ) (ht : 0 < t) :
    Real.rpow (1 + t⁻¹ * |x|) (1 / 2 : ℝ) * scaledBracketBump 2 t x =
      scaledBracketBumpReal (3 / 2 : ℝ) t x := by sorry
