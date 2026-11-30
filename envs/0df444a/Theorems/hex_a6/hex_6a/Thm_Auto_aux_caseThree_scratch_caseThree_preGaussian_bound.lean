-- Prove2me | Theorems.hex_a6.hex_6a.Thm_Auto_aux_caseThree_scratch_caseThree_preGaussian_bound
-- name    : Auto.aux_caseThree.scratch_caseThree_preGaussian_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:00:48.841128+00:00
-- url     : https://prove2.me/theorems/a66ac8ad-ee19-5cc6-a0fd-e0907fa77d97
-- title:
--   aux case Three: scratch case Three pre Gaussian bound
-- statement:
--   The central-band convolution is reduced to the fixed 36-slot Case-3
--   decoder, before applying Gaussian domination to each slot.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13616-L13702
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13616-L13702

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

theorem Auto.aux_caseThree.scratch_caseThree_preGaussian_bound {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (v : RealPlane) (hzero : ι.1.1 = 0) :
    |nMultiplier γ hkn ι i j v| ≤
      (C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2) *
        C_hKernelEstimateGaussianDomination *
        (9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
        ∑ b ∈ scratch_caseThreeB,
          aux_kernelBracketProduct
            (scratch_caseThreeSlotNat γ i
              (scratch_caseThreeLambdaMinus γ ι i)
              (scratch_caseThreeLambdaPlus γ ι i) b) j v := by sorry
