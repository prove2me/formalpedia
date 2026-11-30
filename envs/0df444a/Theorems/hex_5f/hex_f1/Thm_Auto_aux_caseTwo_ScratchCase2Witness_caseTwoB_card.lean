-- Prove2me | Theorems.hex_5f.hex_f1.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoB_card
-- name    : Auto.aux_caseTwo.ScratchCase2Witness.caseTwoB_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:58:12.485383+00:00
-- url     : https://prove2.me/theorems/5ff133c2-684a-52c2-9f52-eedb714203dc
-- title:
--   Scratch Case2 Witness: case Two B card
-- statement:
--   The Scratch Case2 Witness construction uses the case Two B card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10156-L10157
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10156-L10157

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
open Auto.aux_caseTwo.ScratchCase2Witness

theorem Auto.aux_caseTwo.ScratchCase2Witness.caseTwoB_card : caseTwoB.card ≤ C_gaussianDominationCombinedCard := by sorry
