-- Prove2me | Theorems.hex_ae.hex_d6.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_u0_bound_to_slots
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_u0_bound_to_slots
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:12:43.909143+00:00
-- url     : https://prove2.me/theorems/aed60b40-3494-507d-889c-95dee4c89b5b
-- title:
--   Scratch Case2 Cohesive: scratch case Two u0 bound to slots
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two u0 bound to slots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11042-L11064
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11042-L11064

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_u0_bound_to_slots
    (lam : ℤ → ℝ) (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s))
    (j : ℤ) (v : RealPlane) (hqu : q.2 = 0)
    (I A r : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hmain : I ≤ 9 * A * r * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
      (scaledBracketBump 2 (q.1 0 j) v.1 *
          scaledBracketBump 2 (max (lam j) (q.1 1 j)) v.2 +
        scaledBracketBump 2 (lam j) v.1 *
          scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j)) v.2 +
        scaledBracketBump 2 (lam j) ((v.1 + v.2) / Real.sqrt 2) *
          scaledBracketBump 2 (max (q.1 0 j) (q.1 1 j))
            ((v.1 - v.2) / Real.sqrt 2))) :
    I ≤ 9 * A * r * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
      ∑ s : Fin 5, scratch_caseTwoSlotTerm lam q j v s := by sorry
