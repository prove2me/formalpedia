-- Prove2me | Theorems.hex_6d.hex_29.Thm_Auto_aux_standardBumpRescale_translation_integral_norm
-- name    : Auto.aux_standardBumpRescale_translation_integral_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:44:13.391192+00:00
-- url     : https://prove2.me/theorems/6d292fa8-21e0-534a-b19a-36d2ca5baf83
-- title:
--   Auto: aux standard Bump Rescale translation integral norm
-- statement:
--   Change of scale for the translated standard bump.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1925-L1952
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1925-L1952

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

theorem Auto.aux_standardBumpRescale_translation_integral_norm
    (t q : ℝ) (ht : 0 < t) :
    (∫ y : ℝ, |standardBumpRescale t (y - q) - standardBumpRescale t y|) =
      ∫ z : ℝ, |standardBump (z - q / t) - standardBump z| := by sorry
