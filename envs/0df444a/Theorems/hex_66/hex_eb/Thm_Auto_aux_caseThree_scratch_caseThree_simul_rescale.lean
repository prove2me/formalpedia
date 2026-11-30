-- Prove2me | Theorems.hex_66.hex_eb.Thm_Auto_aux_caseThree_scratch_caseThree_simul_rescale
-- name    : Auto.aux_caseThree.scratch_caseThree_simul_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:31:07.697011+00:00
-- url     : https://prove2.me/theorems/66ebab47-e7f7-4091-a3ee-b3b031472a71
-- title:
--   aux case Three: scratch case Three simul rescale
-- statement:
--   The aux case Three construction uses the scratch case Three simul rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12195-L12207
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12195-L12207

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
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform

theorem Auto.aux_caseThree.scratch_caseThree_simul_rescale (N : ℕ) (c s x : ℝ) (hc : 0 < c) :
    c * scaledBracketBump N (c * s) (c * x) = scaledBracketBump N s x := by sorry
