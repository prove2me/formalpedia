-- Prove2me | Theorems.hex_56.hex_23.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoOccurrence_mem
-- name    : Auto.aux_caseTwo.ScratchCase2Witness.caseTwoOccurrence_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:23:53.201181+00:00
-- url     : https://prove2.me/theorems/5623d5c5-fbf6-5991-a7b6-1874565c4cce
-- title:
--   Scratch Case2 Witness: case Two Occurrence mem
-- statement:
--   The Scratch Case2 Witness construction uses the case Two Occurrence mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10069-L10073
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10069-L10073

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

theorem Auto.aux_caseTwo.ScratchCase2Witness.caseTwoOccurrence_mem (P : Multiset (SequencePair × Fin 2))
    (k : Fin P.card) : caseTwoOccurrence P k ∈ P := by sorry
