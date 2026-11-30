-- Prove2me | Theorems.hex_70.hex_b6.Thm_Auto_aux_caseThree_scratch_caseThree_u1_output_le_slots
-- name    : Auto.aux_caseThree.scratch_caseThree_u1_output_le_slots
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:54:08.25089+00:00
-- url     : https://prove2.me/theorems/70b61e8a-c5f2-5a93-ad45-7d3f77af51a7
-- title:
--   aux case Three: scratch case Three u1 output le slots
-- statement:
--   The aux case Three construction uses the scratch case Three u1 output le slots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13388-L13406
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13388-L13406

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

theorem Auto.aux_caseThree.scratch_caseThree_u1_output_le_slots
    (lam : ℤ → ℝ) (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s))
    (j : ℤ) (v : RealPlane) (hqu : q.2 = 1) :
    scaledBracketBump 2 (max (lam j) (q.1 0 j)) (W 1 v).1 *
        scaledBracketBump 2 (q.1 1 j) (W 1 v).2 ≤
      ∑ r : Fin 3, scratch_caseThreeSlotTerm lam q j v r := by sorry
