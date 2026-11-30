-- Prove2me | Theorems.hex_9f.hex_60.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoExactSlotOf_spaced
-- name    : Auto.aux_caseTwo.ScratchCase2Witness.caseTwoExactSlotOf_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:18:34.918181+00:00
-- url     : https://prove2.me/theorems/9f60331c-f98f-5823-aa8e-8acee3e63094
-- title:
--   Scratch Case2 Witness: case Two Exact Slot Of spaced
-- statement:
--   The Scratch Case2 Witness construction uses the case Two Exact Slot Of spaced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10101-L10132
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10101-L10132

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

theorem Auto.aux_caseTwo.ScratchCase2Witness.caseTwoExactSlotOf_spaced (lam : ℤ → ℝ) (hlam : SpacedSequence lam)
    (q : SequencePair × Fin 2) (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (r : Fin 5) :
    ∀ s : Fin 2, SpacedSequence ((caseTwoExactSlotOf lam q r).1 s) := by sorry
