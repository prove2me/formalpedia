-- Prove2me | Theorems.hex_9d.hex_99.Thm_Auto_aux_realConvolution_nRho_sigmaSq_vertical_eq
-- name    : Auto.aux_realConvolution_nRho_sigmaSq_vertical_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:13:55.710003+00:00
-- url     : https://prove2.me/theorems/9d996bde-fdcb-527f-a63a-946ed913355c
-- title:
--   Auto: aux real Convolution n Rho sigma Sq vertical eq
-- statement:
--   The endpoint central N-rho convolved with two sigma factors reconstructs L.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4549-L4579
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4549-L4579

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

theorem Auto.aux_realConvolution_nRho_sigmaSq_vertical_eq
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 = 0) (hk : ¬ γ.k < n - 1) :
    realConvolution (nMultiplierRho γ hkn ι i j)
      (realConvolution (sigmaMultiplier γ ι i j) (sigmaMultiplier γ ι i j)) =
      fun x => standardBumpRescale (γ.scales i 1 (j + ι.1.2 - 1)) x -
        standardBumpRescale (γ.scales i 1 (j + ι.1.2)) x := by sorry
