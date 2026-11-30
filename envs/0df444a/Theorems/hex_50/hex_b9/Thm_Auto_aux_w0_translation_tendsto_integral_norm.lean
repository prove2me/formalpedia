-- Prove2me | Theorems.hex_50.hex_b9.Thm_Auto_aux_w0_translation_tendsto_integral_norm
-- name    : Auto.aux_w0_translation_tendsto_integral_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:21:40.286605+00:00
-- url     : https://prove2.me/theorems/50b9cc42-b8e4-5a36-bfab-3bc5a8ed6fe0
-- title:
--   Auto: aux w0 translation tendsto integral norm
-- statement:
--   Translation is continuous in the ordinary `L¹` norm for Wiener functions.  This is used
--   for the small-scale limit in `lMultiplierAtScale_tendsto_hMultiplier`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L351-L400
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L351-L400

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

theorem Auto.aux_w0_translation_tendsto_integral_norm
    {f : RealPlane → ℝ} (hf : MemW0 f) :
    Tendsto (fun p : RealPlane => ∫ v : RealPlane, ‖f (v - p) - f v‖)
      (nhds 0) (nhds 0) := by sorry
