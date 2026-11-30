-- Prove2me | Theorems.hex_a1.hex_af.Thm_Auto_aux_shear_difference_integral_tendsto
-- name    : Auto.aux_shear_difference_integral_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:27:35.798525+00:00
-- url     : https://prove2.me/theorems/a1afc4f1-b840-5bf9-a2f8-a70815b65ff7
-- title:
--   Auto: aux shear difference integral tendsto
-- statement:
--   Dominated convergence for the outer shear-error integral.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L535-L563
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L535-L563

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

theorem Auto.aux_shear_difference_integral_tendsto
    {f : RealPlane → ℝ} (hf : MemW0 f) :
    Tendsto (fun t : ℝ => ∫ q : ℝ, ∫ v : RealPlane,
      ‖standardBump q * (f (v - q • (t, t)) - f v)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by sorry
