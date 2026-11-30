-- Prove2me | Theorems.hex_79.hex_d0.Thm_Auto_aux_fourierPlaneComplex_diagonalConvolution
-- name    : Auto.aux_fourierPlaneComplex_diagonalConvolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:29:33.672135+00:00
-- url     : https://prove2.me/theorems/79d039df-706a-51a7-a862-a384f2869029
-- title:
--   Auto: aux fourier Plane Complex diagonal Convolution
-- statement:
--   Fourier transform of convolution along the diagonal in the product-coordinate model.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L854-L974
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L854-L974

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

theorem Auto.aux_fourierPlaneComplex_diagonalConvolution
    (F : RealPlane → ℂ) (ρ : ℝ → ℂ) (hFcont : Continuous F) (hFint : Integrable F)
    (hρcont : Continuous ρ) (hρint : Integrable ρ)
    (ξ : RealPlane) :
    aux_fourierPlaneComplex (fun v => ∫ p : ℝ, F (v.1 - p, v.2 - p) * ρ p) ξ =
      aux_fourierPlaneComplex F ξ * aux_fourierRealComplex ρ (ξ.1 + ξ.2) := by sorry
