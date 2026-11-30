-- Prove2me | Theorems.hex_d9.hex_73.Thm_Auto_aux_lMultiplierAtScale_largeScaleConvolution_bound
-- name    : Auto.aux_lMultiplierAtScale_largeScaleConvolution_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:20:17.064324+00:00
-- url     : https://prove2.me/theorems/d973eb01-df59-5f15-8775-eb220e9b65c7
-- title:
--   Auto: aux l Multiplier At Scale large Scale Convolution bound
-- statement:
--   Cancellation bounds the diagonal convolution by the translated bump error.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2165-L2286
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2165-L2286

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

theorem Auto.aux_lMultiplierAtScale_largeScaleConvolution_bound
    {F : RealPlane → ℝ} (hF : MemW0 F)
    (hzero : ∀ x : ℝ, (∫ q : ℝ, F (x, q)) = 0)
    (t : ℝ) (ht : 0 < t) :
    (∫ xy : RealPlane, |∫ q : ℝ,
      F (xy.1, q) * standardBumpRescale t (xy.2 - q)|) ≤
      ∫ q : ℝ, (∫ x : ℝ, ‖F (x, q)‖) *
        (∫ z : ℝ, ‖standardBump (z - q / t) - standardBump z‖) := by sorry
