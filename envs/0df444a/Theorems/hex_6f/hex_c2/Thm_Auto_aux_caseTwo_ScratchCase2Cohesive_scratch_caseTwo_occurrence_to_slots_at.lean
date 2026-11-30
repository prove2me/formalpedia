-- Prove2me | Theorems.hex_6f.hex_c2.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_occurrence_to_slots_at
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_occurrence_to_slots_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:21:13.764548+00:00
-- url     : https://prove2.me/theorems/6fc227ee-8b8f-5d54-b9be-a3cbd196ab6c
-- title:
--   Scratch Case2 Cohesive: scratch case Two occurrence to slots at
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two occurrence to slots at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11462-L11481
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11462-L11481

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

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_occurrence_to_slots_at {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hnegative : ι.1.1 < 0)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelDerivativeGaussianBound γ i P)
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) (v : RealPlane) :
    (∫ p : ℝ, |scratch_caseTwoPrimitive γ hkn ι i j p| *
      (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p))) ≤
      (27 * C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
        C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
        Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
        ∑ r : Fin 5, scratch_caseTwoSlotTerm (scratch_caseTwoLambda γ ι i) q j v r := by sorry
