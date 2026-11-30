-- Prove2me | Theorems.hex_49.hex_69.Thm_Auto_aux_fourierPlane_lMultiplier_vertical
-- name    : Auto.aux_fourierPlane_lMultiplier_vertical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:30:17.483591+00:00
-- url     : https://prove2.me/theorems/49697605-5c0d-45ae-a5a6-fd42cd41ff9c
-- title:
--   Auto: aux fourier Plane l Multiplier vertical
-- statement:
--   Fourier factorization of `L` in the central multiplier-index branch.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1026-L1051
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1026-L1051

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

theorem Auto.aux_fourierPlane_lMultiplier_vertical {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 = 0) (ξ : RealPlane) :
    aux_fourierPlane (lMultiplier γ ι i j) ξ =
      aux_fourierPlane (hMultiplier γ i j) ξ *
        aux_fourierReal (fun p : ℝ =>
          standardBumpRescale (γ.scales i 1 (j + ι.1.2 - 1)) p -
            standardBumpRescale (γ.scales i 1 (j + ι.1.2)) p) (ξ.1 + ξ.2) := by sorry
