-- Prove2me | Theorems.hex_54.hex_7e.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_scaledBracketBump_neg
-- name    : Auto.aux_caseTwo.ScratchCase2Fourier.scratch_scaledBracketBump_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:42:20.718984+00:00
-- url     : https://prove2.me/theorems/547e5495-6bcc-51da-8c23-1f29048209e3
-- title:
--   Scratch Case2 Fourier: scratch scaled Bracket Bump neg
-- statement:
--   The Scratch Case2 Fourier construction uses the scratch scaled Bracket Bump neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8417-L8420
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8417-L8420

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

theorem Auto.aux_caseTwo.ScratchCase2Fourier.scratch_scaledBracketBump_neg (N : ℕ) (s x : ℝ) :
    scaledBracketBump N s (-x) = scaledBracketBump N s x := by sorry
