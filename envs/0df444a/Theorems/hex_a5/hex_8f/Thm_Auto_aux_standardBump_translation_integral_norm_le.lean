-- Prove2me | Theorems.hex_a5.hex_8f.Thm_Auto_aux_standardBump_translation_integral_norm_le
-- name    : Auto.aux_standardBump_translation_integral_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:45:51.762248+00:00
-- url     : https://prove2.me/theorems/a58f1274-ea30-5cfd-bd5c-877cfe6768f4
-- title:
--   Auto: aux standard Bump translation integral norm le
-- statement:
--   A uniform `L¹` bound for translated standard-bump differences.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1955-L1973
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1955-L1973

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

theorem Auto.aux_standardBump_translation_integral_norm_le (r : ℝ) :
    (∫ z : ℝ, ‖standardBump (z - r) - standardBump z‖) ≤
      2 * ∫ z : ℝ, ‖standardBump z‖ := by sorry
