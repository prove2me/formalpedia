-- Prove2me | Theorems.hex_cd.hex_16.Thm_Auto_aux_caseThree_scratch_caseThree_fourScale_nonneg
-- name    : Auto.aux_caseThree.scratch_caseThree_fourScale_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:39:00.072674+00:00
-- url     : https://prove2.me/theorems/cd166599-cbdb-5308-bed4-de95a5531caf
-- title:
--   aux case Three: scratch case Three four Scale nonneg
-- statement:
--   The aux case Three construction uses the scratch case Three four Scale nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12540-L12549
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12540-L12549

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

theorem Auto.aux_caseThree.scratch_caseThree_fourScale_nonneg :
    0 ≤ C_fourScaleGaussianKernel 2 := by sorry
