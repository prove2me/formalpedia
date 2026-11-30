-- Prove2me | Theorems.hex_4f.hex_fb.Thm_Auto_aux_w0_translation_integral_norm_continuous_oneDim
-- name    : Auto.aux_w0_translation_integral_norm_continuous_oneDim
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:47:01.608641+00:00
-- url     : https://prove2.me/theorems/4ffbc203-c802-5450-be9b-91a4bb5b6b8f
-- title:
--   Auto: aux w0 translation integral norm continuous one Dim
-- statement:
--   The one-dimensional translation-distance functional of a Wiener function is continuous.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1976-L2042
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1976-L2042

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

theorem Auto.aux_w0_translation_integral_norm_continuous_oneDim
    {f : ℝ → ℝ} (hf : MemW0 f) :
    Continuous (fun p : ℝ => ∫ z : ℝ, ‖f (z - p) - f z‖) := by sorry
