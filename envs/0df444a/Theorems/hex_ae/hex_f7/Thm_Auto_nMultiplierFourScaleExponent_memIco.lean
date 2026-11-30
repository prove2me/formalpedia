-- Prove2me | Theorems.hex_ae.hex_f7.Thm_Auto_nMultiplierFourScaleExponent_memIco
-- name    : Auto.nMultiplierFourScaleExponent_memIco
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:22:03.479731+00:00
-- url     : https://prove2.me/theorems/aef72362-6e7c-5685-830e-9b0207ab7820
-- title:
--   Auto: n Multiplier Four Scale Exponent mem Ico
-- statement:
--   The exponent used for N multipliers lies in the range of the four-scale theorem.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3668-L3671
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3668-L3671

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

theorem Auto.nMultiplierFourScaleExponent_memIco {n : ℕ} (γ : GeometricParameters n) :
    nMultiplierFourScaleExponent γ ∈ Set.Ico (-1 : ℝ) 0 := by sorry
