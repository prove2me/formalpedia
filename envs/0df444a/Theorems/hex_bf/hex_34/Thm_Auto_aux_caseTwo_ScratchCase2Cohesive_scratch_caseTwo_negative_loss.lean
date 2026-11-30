-- Prove2me | Theorems.hex_bf.hex_34.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_negative_loss
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_negative_loss
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:05:33.784594+00:00
-- url     : https://prove2.me/theorems/bf345e5f-3d87-530a-80d3-f6b46a7f8522
-- title:
--   Scratch Case2 Cohesive: scratch case Two negative loss
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two negative loss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10538-L10567
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10538-L10567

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_negative_loss {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (hnegative : ι.1.1 < 0) :
    (2 : ℝ) ^ (ι.1.1 + 1) ≤
      2 * Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) := by sorry
