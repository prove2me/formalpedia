-- Prove2me | Theorems.hex_91.hex_1a.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_scaledBracketBumpReal_le_inv
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_scaledBracketBumpReal_le_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:19:37.381753+00:00
-- url     : https://prove2.me/theorems/911ad00c-454e-598f-91b9-a5261bbdd27c
-- title:
--   Scratch Case2 Cohesive: scratch case Two scaled Bracket Bump Real le inv
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two scaled Bracket Bump Real le inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10659-L10669
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10659-L10669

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_scaledBracketBumpReal_le_inv
    (N s x : ℝ) (hN : 0 ≤ N) (hs : 0 < s) :
    scaledBracketBumpReal N s x ≤ s⁻¹ := by sorry
