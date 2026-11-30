-- Prove2me | Theorems.hex_7f.hex_9e.Thm_Auto_aux_caseThree_scratch_caseThree_sum_fin3
-- name    : Auto.aux_caseThree.scratch_caseThree_sum_fin3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:26:15.19412+00:00
-- url     : https://prove2.me/theorems/7f9e7348-460e-5519-ae83-4bcbe7fedc7e
-- title:
--   aux case Three: scratch case Three sum fin3
-- statement:
--   The aux case Three construction uses the scratch case Three sum fin3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13337-L13340
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13337-L13340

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
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform

theorem Auto.aux_caseThree.scratch_caseThree_sum_fin3 (f : Fin 3 → ℝ) :
    (∑ r : Fin 3, f r) = f 0 + f 1 + f 2 := by sorry
