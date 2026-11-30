-- Prove2me | Theorems.hex_8e.hex_45.Thm_Auto_aux_lMultiplierAtScale_error_le
-- name    : Auto.aux_lMultiplierAtScale_error_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:28:44.369982+00:00
-- url     : https://prove2.me/theorems/8e4505fa-255f-5853-b696-4da98533102f
-- title:
--   Auto: aux l Multiplier At Scale error le
-- statement:
--   The outer `L¹` bound for the scaled convolution error, including the Fubini swap.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L615-L663
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L615-L663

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

theorem Auto.aux_lMultiplierAtScale_error_le
    {f : RealPlane → ℝ} (hf : MemW0 f) (t : ℝ) (ht : 0 < t) :
    (∫ v : RealPlane, |(∫ p : ℝ,
      f (v.1 - p, v.2 - p) * standardBumpRescale t p) - f v|) ≤
      ∫ q : ℝ, ∫ v : RealPlane,
        ‖standardBump q * (f (v - q • (t, t)) - f v)‖ := by sorry
