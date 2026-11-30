-- Prove2me | Theorems.hex_67.hex_d8.Thm_Auto_aux_realConvolution_nRho_sigma_negative_eq
-- name    : Auto.aux_realConvolution_nRho_sigma_negative_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:11:37.59464+00:00
-- url     : https://prove2.me/theorems/67d8300b-c3b1-566c-a6d9-d58e0c32a1f1
-- title:
--   Auto: aux real Convolution n Rho sigma negative eq
-- statement:
--   The interior negative N-rho convolved with sigma reconstructs the L bump difference.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4400-L4438
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4400-L4438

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

theorem Auto.aux_realConvolution_nRho_sigma_negative_eq
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 ≠ 0) (hnegative : ι.1.1 < 0) (hk : γ.k < n - 1) :
    realConvolution (nMultiplierRho γ hkn ι i j) (sigmaMultiplier γ ι i j) =
      fun x => standardBumpRescale ((2 : ℝ) ^ ι.1.1 *
        γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) x -
        standardBumpRescale ((2 : ℝ) ^ (ι.1.1 + 1) *
          γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) x := by sorry
