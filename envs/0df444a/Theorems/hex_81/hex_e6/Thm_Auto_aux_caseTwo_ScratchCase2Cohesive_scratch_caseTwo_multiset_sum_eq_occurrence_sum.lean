-- Prove2me | Theorems.hex_81.hex_e6.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_multiset_sum_eq_occurrence_sum
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_multiset_sum_eq_occurrence_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:21:52.865146+00:00
-- url     : https://prove2.me/theorems/81e64e32-80c7-5932-a870-a3829a8e6188
-- title:
--   Scratch Case2 Cohesive: scratch case Two multiset sum eq occurrence sum
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two multiset sum eq occurrence sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11483-L11495
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11483-L11495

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_multiset_sum_eq_occurrence_sum
    {R : Type*} [AddCommMonoid R] (P : Multiset (SequencePair × Fin 2))
    (F : SequencePair × Fin 2 → R) :
    (P.map F).sum = ∑ k : Fin P.card, F (ScratchCase2Witness.caseTwoOccurrence P k) := by sorry
