-- Prove2me | Theorems.hex_ad.hex_e0.Thm_Auto_aux_lMultiplierAtScale_tendsto_integral_norm_atTop
-- name    : Auto.aux_lMultiplierAtScale_tendsto_integral_norm_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:47:37.184546+00:00
-- url     : https://prove2.me/theorems/ade0c436-ed9e-51a0-b7a1-221f07c234ed
-- title:
--   Auto: aux l Multiplier At Scale tendsto integral norm at Top
-- statement:
--   The raw large-scale `L¹` convergence for $L_{\gamma,t}$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2289-L2356
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2289-L2356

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

theorem Auto.aux_lMultiplierAtScale_tendsto_integral_norm_atTop
    {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) :
    Tendsto (fun t : ℝ => ∫ v : RealPlane, |lMultiplierAtScale γ t i j v|)
      atTop (nhds 0) := by sorry
