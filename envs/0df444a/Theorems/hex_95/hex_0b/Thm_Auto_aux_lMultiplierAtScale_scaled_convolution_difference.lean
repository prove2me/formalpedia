-- Prove2me | Theorems.hex_95.hex_0b.Thm_Auto_aux_lMultiplierAtScale_scaled_convolution_difference
-- name    : Auto.aux_lMultiplierAtScale_scaled_convolution_difference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:27:58.208962+00:00
-- url     : https://prove2.me/theorems/950bf2d1-7a17-504c-80f9-846bc0a39510
-- title:
--   Auto: aux l Multiplier At Scale scaled convolution difference
-- statement:
--   The difference between a scaled bump convolution and its input is its scaled shear error.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L566-L612
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L566-L612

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

theorem Auto.aux_lMultiplierAtScale_scaled_convolution_difference
    {f : RealPlane → ℝ} (hf : MemW0 f) (t : ℝ) (ht : 0 < t) (v : RealPlane) :
    (∫ p : ℝ, f (v.1 - p, v.2 - p) * standardBumpRescale t p) - f v =
      ∫ q : ℝ, standardBump q * (f (v - q • (t, t)) - f v) := by sorry
