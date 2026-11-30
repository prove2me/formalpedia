-- Prove2me | Theorems.hex_58.hex_50.Thm_Auto_aux_fourierPlane_lMultiplierAtScale
-- name    : Auto.aux_fourierPlane_lMultiplierAtScale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:42:08.576877+00:00
-- url     : https://prove2.me/theorems/5850e0e3-9349-5bd5-ba6f-815bbf8cd705
-- title:
--   Auto: aux fourier Plane l Multiplier At Scale
-- statement:
--   Fourier factorization of the one-scale diagonal convolution defining `L`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1013-L1023
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1013-L1023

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

theorem Auto.aux_fourierPlane_lMultiplierAtScale {n : ℕ} (γ : GeometricParameters n)
    {t : ℝ} (ht : 0 < t) (i : Fin γ.k) (j : ℤ) (ξ : RealPlane) :
    aux_fourierPlane (lMultiplierAtScale γ t i j) ξ =
      aux_fourierPlane (hMultiplier γ i j) ξ *
        aux_fourierReal (standardBumpRescale t) (ξ.1 + ξ.2) := by sorry
