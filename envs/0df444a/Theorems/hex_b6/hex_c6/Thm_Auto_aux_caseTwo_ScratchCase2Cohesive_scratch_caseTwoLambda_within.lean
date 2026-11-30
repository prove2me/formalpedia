-- Prove2me | Theorems.hex_b6.hex_c6.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwoLambda_within
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwoLambda_within
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:04:26.924135+00:00
-- url     : https://prove2.me/theorems/b6c6284c-8972-5106-9ce0-d2f5d89fb407
-- title:
--   Scratch Case2 Cohesive: scratch case Two Lambda within
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two Lambda within property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10495-L10536
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10495-L10536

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwoLambda_within {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (hnegative : ι.1.1 < 0) :
    WithinSequenceDistance (γ.scales i 1) (scratch_caseTwoLambda γ ι i)
      (geometricDelta γ + ι.1.1.natAbs) := by sorry
