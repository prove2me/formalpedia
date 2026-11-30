-- Prove2me | Theorems.hex_89.hex_fd.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwoSlotTerm_nonneg
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwoSlotTerm_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:27:07.791234+00:00
-- url     : https://prove2.me/theorems/89fdd231-fdfa-5225-9f7f-6b0a8b1c81af
-- title:
--   Scratch Case2 Cohesive: scratch case Two Slot Term nonneg
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two Slot Term nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10963-L10969
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10963-L10969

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwoSlotTerm_nonneg
    (lam : ℤ → ℝ) (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (j : ℤ) (v : RealPlane) (r : Fin 5) :
    0 ≤ scratch_caseTwoSlotTerm lam q j v r := by sorry
