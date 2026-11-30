-- Prove2me | Theorems.hex_4b.hex_84.Thm_Auto_aux_gaussianWeightMoment_square_summable
-- name    : Auto.aux_gaussianWeightMoment_square_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:59:35.998521+00:00
-- url     : https://prove2.me/theorems/4b841552-3a74-527b-92c8-2505e47cc954
-- title:
--   Auto: aux gaussian Weight Moment square summable
-- statement:
--   The Auto construction uses the aux gaussian Weight Moment square summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5670-L5682
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5670-L5682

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

theorem Auto.aux_gaussianWeightMoment_square_summable :
    Summable (fun a : ℕ => ((a : ℝ) + 1) ^ (2 : ℕ) * (17 / 24 : ℝ) ^ a) := by sorry
