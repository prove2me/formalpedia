-- Prove2me | Theorems.hex_9f.hex_54.Thm_Auto_aux_fourierReal_nMultiplierRho_positive
-- name    : Auto.aux_fourierReal_nMultiplierRho_positive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:27:28.273022+00:00
-- url     : https://prove2.me/theorems/9f5433b1-af8b-5389-ab56-afd9df31d85b
-- title:
--   Auto: aux fourier Real n Multiplier Rho positive
-- statement:
--   The raw Fourier transform of the positive-band N kernel.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3858-L3912
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3858-L3912

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_fourierReal_nMultiplierRho_positive {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 ≠ 0) (hpositive : 0 < ι.1.1) (u : ℝ) :
    aux_fourierReal (nMultiplierRho γ hkn ι i j) u =
      fourScaleGaussianRhoFrequency
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ) - 1))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ)))
        ((2 : ℝ) ^ (ι.1.1 - 1) * γ.scales i 1 (j + (geometricDelta γ : ℤ)))
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j + (geometricDelta γ : ℤ)))
        (nMultiplierFourScaleExponent γ) u := by sorry
