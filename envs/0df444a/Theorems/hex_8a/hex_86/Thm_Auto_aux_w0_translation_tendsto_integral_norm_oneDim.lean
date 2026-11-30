-- Prove2me | Theorems.hex_8a.hex_86.Thm_Auto_aux_w0_translation_tendsto_integral_norm_oneDim
-- name    : Auto.aux_w0_translation_tendsto_integral_norm_oneDim
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:19:16.145723+00:00
-- url     : https://prove2.me/theorems/8a86d0db-b15e-513d-b0c4-b6c2f2b93e92
-- title:
--   Auto: aux w0 translation tendsto integral norm one Dim
-- statement:
--   Translation is continuous in ordinary `L¹` for one-dimensional Wiener functions.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1875-L1922
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1875-L1922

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

theorem Auto.aux_w0_translation_tendsto_integral_norm_oneDim
    {f : ℝ → ℝ} (hf : MemW0 f) :
    Tendsto (fun p : ℝ => ∫ v : ℝ, ‖f (v - p) - f v‖)
      (nhds 0) (nhds 0) := by sorry
