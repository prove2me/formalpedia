-- Prove2me | Theorems.hex_59.hex_71.Thm_Auto_aux_fourierPlane_lMultiplier_positive_phiHat
-- name    : Auto.aux_fourierPlane_lMultiplier_positive_phiHat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:42:56.456685+00:00
-- url     : https://prove2.me/theorems/59717223-683b-5d4e-a43e-f77705713b12
-- title:
--   Auto: aux fourier Plane l Multiplier positive phi Hat
-- statement:
--   Fourier-side bump factor in the positive branch of `L`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1278-L1294
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1278-L1294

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

theorem Auto.aux_fourierPlane_lMultiplier_positive_phiHat {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 ≠ 0) (hpositive : 0 < ι.1.1) (ξ : RealPlane) :
    aux_fourierPlane (lMultiplier γ ι i j) ξ =
      aux_fourierPlane (hMultiplier γ i j) ξ *
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
          (((2 : ℝ) ^ (ι.1.1 - 1) * γ.scales i 1
            (j + (geometricDelta γ : ℤ))) * (ξ.1 + ξ.2)) -
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
          (((2 : ℝ) ^ ι.1.1 * γ.scales i 1
            (j + (geometricDelta γ : ℤ))) * (ξ.1 + ξ.2))) := by sorry
