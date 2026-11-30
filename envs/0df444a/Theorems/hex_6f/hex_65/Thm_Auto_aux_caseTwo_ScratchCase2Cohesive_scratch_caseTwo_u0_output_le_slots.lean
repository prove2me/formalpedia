-- Prove2me | Theorems.hex_6f.hex_65.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_u0_output_le_slots
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_u0_output_le_slots
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:10:50.935925+00:00
-- url     : https://prove2.me/theorems/6f658da9-3753-50f6-b5c1-30596759cc66
-- title:
--   Scratch Case2 Cohesive: scratch case Two u0 output le slots
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two u0 output le slots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10977-L11024
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10977-L11024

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_u0_output_le_slots
    (lam : ℤ → ℝ) (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s))
    (j : ℤ) (v : RealPlane) (hqu : q.2 = 0) :
    scaledBracketBump 2 (q.1 0 j) v.1 *
        scaledBracketBump 2 (max (lam j) (q.1 1 j)) v.2 +
      scaledBracketBump 2 (lam j) v.1 *
        scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) v.2 +
      scaledBracketBump 2 (lam j) ((v.1 + v.2) / Real.sqrt 2) *
        scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j))
          ((v.1 - v.2) / Real.sqrt 2) ≤
      ∑ r : Fin 5, scratch_caseTwoSlotTerm lam q j v r := by sorry
