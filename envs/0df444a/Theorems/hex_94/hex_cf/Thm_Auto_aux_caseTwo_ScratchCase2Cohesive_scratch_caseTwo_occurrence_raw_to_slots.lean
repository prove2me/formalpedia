-- Prove2me | Theorems.hex_94.hex_cf.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_occurrence_raw_to_slots
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_occurrence_raw_to_slots
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:15:29.070324+00:00
-- url     : https://prove2.me/theorems/94cf8b28-8253-5bee-8800-569d0ab25a68
-- title:
--   Scratch Case2 Cohesive: scratch case Two occurrence raw to slots
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two occurrence raw to slots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11076-L11183
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11076-L11183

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_occurrence_raw_to_slots {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hnegative : ι.1.1 < 0)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelDerivativeGaussianBound γ i P)
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) (w0 w1 : ℝ) :
    (∫ p : ℝ, |scratch_caseTwoPrimitive γ hkn ι i j p| *
      (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p))) ≤
      9 * ((3 / 2 : ℝ) * C_standardBumpPropertiesTilde 0 3 *
        C_fourScaleGaussianKernel 3) * (2 : ℝ) ^ (ι.1.1 + 1) *
        C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
        ∑ r : Fin 5, scratch_caseTwoSlotTerm (scratch_caseTwoLambda γ ι i) q j
          (w0 - w1, w0 + w1) r := by sorry
