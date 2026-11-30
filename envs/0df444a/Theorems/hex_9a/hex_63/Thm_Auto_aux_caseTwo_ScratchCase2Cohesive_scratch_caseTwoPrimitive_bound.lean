-- Prove2me | Theorems.hex_9a.hex_63.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwoPrimitive_bound
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwoPrimitive_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:18:55.755135+00:00
-- url     : https://prove2.me/theorems/9a63ecb8-0bc6-53e7-bf41-1bef5f2ce6c0
-- title:
--   Scratch Case2 Cohesive: scratch case Two Primitive bound
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two Primitive bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10573-L10617
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10573-L10617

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwoPrimitive_bound {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hnegative : ι.1.1 < 0) (p : ℝ) :
    |scratch_caseTwoPrimitive γ hkn ι i j p| ≤
      ((3 / 2 : ℝ) * C_standardBumpPropertiesTilde 0 3 *
        C_fourScaleGaussianKernel 3) * scratch_caseTwoLambda γ ι i j *
        scaledBracketBump 2 (scratch_caseTwoLambda γ ι i j) p := by sorry
