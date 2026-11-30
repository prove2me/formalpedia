-- Prove2me | Theorems.hex_5f.hex_89.Thm_Auto_aux_lMultiplierAtScale_rescale_convolution
-- name    : Auto.aux_lMultiplierAtScale_rescale_convolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:22:39.402187+00:00
-- url     : https://prove2.me/theorems/5f89d24b-52d7-56aa-bca5-b91ef989357c
-- title:
--   Auto: aux l Multiplier At Scale rescale convolution
-- statement:
--   Change of variables for the rescaled bump convolution used in `L:F_t`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L403-L423
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L403-L423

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

theorem Auto.aux_lMultiplierAtScale_rescale_convolution
    (f : RealPlane → ℝ) (v : RealPlane) (t : ℝ) (ht : 0 < t) :
    (∫ p : ℝ, f (v.1 - p, v.2 - p) * standardBumpRescale t p) =
      ∫ q : ℝ, f (v.1 - t * q, v.2 - t * q) * standardBump q := by sorry
