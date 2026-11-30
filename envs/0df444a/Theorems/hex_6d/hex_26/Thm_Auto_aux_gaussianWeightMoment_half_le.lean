-- Prove2me | Theorems.hex_6d.hex_26.Thm_Auto_aux_gaussianWeightMoment_half_le
-- name    : Auto.aux_gaussianWeightMoment_half_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:00:19.553083+00:00
-- url     : https://prove2.me/theorems/6d261b4a-bdd9-5078-864a-46298ca9a470
-- title:
--   Auto: aux gaussian Weight Moment half le
-- statement:
--   The Auto construction uses the aux gaussian Weight Moment half le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5712-L5718
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5712-L5718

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

theorem Auto.aux_gaussianWeightMoment_half_le :
    Real.rpow 2 (-(1 / 2 : ℝ)) ≤ (17 / 24 : ℝ) := by sorry
