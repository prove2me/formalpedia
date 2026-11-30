-- Prove2me | Theorems.hex_7e.hex_31.Thm_Auto_aux_caseOne_preGaussian_bound
-- name    : Auto.aux_caseOne_preGaussian_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:30:09.563895+00:00
-- url     : https://prove2.me/theorems/7e31a83b-7c8b-5fcb-903c-85bff8c554ba
-- title:
--   Auto: aux case One pre Gaussian bound
-- statement:
--   Cancellation, the explicit six-term H package, and the two orientation
--   occurrence estimates give a 30-slot real-bracket majorant before Gaussian
--   domination is applied to its slots.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7583-L7635
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7583-L7635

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

theorem Auto.aux_caseOne_preGaussian_bound {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hpositive : 0 < ι.1.1) (w₀ w₁ : ℝ) :
    |nMultiplier γ hkn ι i j (w₀ - w₁, w₀ + w₁)| ≤
      C_hKernelEstimateGaussianDomination *
        ((32 * Real.pi * C_standardBumpPropertiesTilde 0 2 *
          C_meanFourScaleGaussianKernel 2) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
          max (C_twoBumpEstimate (3 / 2) (3 / 2) + 4)
            (4 * C_bumpTriangle (-(1 / 2 : ℝ)) (1 / 2) (3 / 2) (3 / 2) *
              C_twoBumpEstimate (3 / 2) (3 / 2))) *
        ∑ b ∈ caseOneB,
          aux_caseOneSlotProduct j (w₀ - w₁, w₀ + w₁)
            (caseOneSlotNat γ ι i b) := by sorry
