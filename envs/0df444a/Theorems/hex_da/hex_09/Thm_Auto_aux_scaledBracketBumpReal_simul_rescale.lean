-- Prove2me | Theorems.hex_da.hex_09.Thm_Auto_aux_scaledBracketBumpReal_simul_rescale
-- name    : Auto.aux_scaledBracketBumpReal_simul_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:36:15.257145+00:00
-- url     : https://prove2.me/theorems/da09792e-28a4-5ae7-885f-843281931676
-- title:
--   Auto: aux scaled Bracket Bump Real simul rescale
-- statement:
--   A simultaneous spatial-and-scale rescaling leaves a real-exponent bracket bump
--   invariant after its natural prefactor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3128-L3130
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3128-L3130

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

theorem Auto.aux_scaledBracketBumpReal_simul_rescale (N c s x : ℝ) (hc : 0 < c) :
    c * scaledBracketBumpReal N (c * s) (c * x) = scaledBracketBumpReal N s x := by sorry
