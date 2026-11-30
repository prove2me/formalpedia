-- Prove2me | Theorems.hex_63.hex_ca.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_B2_scale_down_sqrt_two
-- name    : Auto.aux_caseTwo.ScratchCase2Fourier.scratch_B2_scale_down_sqrt_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:40:24.458154+00:00
-- url     : https://prove2.me/theorems/63ca379c-f135-5705-b8a6-b01bcaef01ba
-- title:
--   Scratch Case2 Fourier: scratch B2 scale down sqrt two
-- statement:
--   The Scratch Case2 Fourier construction uses the scratch B2 scale down sqrt two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8436-L8450
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8436-L8450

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
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier

theorem Auto.aux_caseTwo.ScratchCase2Fourier.scratch_B2_scale_down_sqrt_two (t x : ℝ) (ht : 0 < t) :
    scaledBracketBump 2 (t / Real.sqrt 2) x ≤
      Real.sqrt 2 * scaledBracketBump 2 t x := by sorry
