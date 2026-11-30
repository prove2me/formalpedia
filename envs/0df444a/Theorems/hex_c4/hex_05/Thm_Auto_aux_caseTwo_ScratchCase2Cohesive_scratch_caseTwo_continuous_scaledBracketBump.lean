-- Prove2me | Theorems.hex_c4.hex_05.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_continuous_scaledBracketBump
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_continuous_scaledBracketBump
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:20:43.025809+00:00
-- url     : https://prove2.me/theorems/c405fb4c-8010-5df7-8377-a6e819149120
-- title:
--   Scratch Case2 Cohesive: scratch case Two continuous scaled Bracket Bump
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two continuous scaled Bracket Bump property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10715-L10722
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10715-L10722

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
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_continuous_scaledBracketBump (N : ℕ) (s : ℝ) :
    Continuous (fun x : ℝ => scaledBracketBump N s x) := by sorry
