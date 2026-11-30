-- Prove2me | Theorems.hex_66.hex_00.Thm_Auto_aux_caseOne_m1_simul_rescale
-- name    : Auto.aux_caseOne_m1_simul_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:08:18.969945+00:00
-- url     : https://prove2.me/theorems/66006524-5e4b-541b-93ac-a17c65c9dd7e
-- title:
--   Auto: aux case One m1 simul rescale
-- statement:
--   Exact simultaneous rescaling used to express the first M₁ coordinate in
--   the formal `W 1` coordinates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6178-L6191
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6178-L6191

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

theorem Auto.aux_caseOne_m1_simul_rescale (N c s x : ℝ) (hc : 0 < c) :
    c * scaledBracketBumpReal N (c * s) (c * x) =
      scaledBracketBumpReal N s x := by sorry
