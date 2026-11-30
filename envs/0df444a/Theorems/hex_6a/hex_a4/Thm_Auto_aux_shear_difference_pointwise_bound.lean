-- Prove2me | Theorems.hex_6a.hex_a4.Thm_Auto_aux_shear_difference_pointwise_bound
-- name    : Auto.aux_shear_difference_pointwise_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:26:41.145637+00:00
-- url     : https://prove2.me/theorems/6aa46ded-b79b-5253-8a68-e6f6b51090cd
-- title:
--   Auto: aux shear difference pointwise bound
-- statement:
--   A domination estimate for the outer shear-error integral.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L521-L532
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L521-L532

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

theorem Auto.aux_shear_difference_pointwise_bound
    {f : RealPlane → ℝ} (hf : MemW0 f) (t q : ℝ) :
    (∫ v : RealPlane, ‖standardBump q *
      (f (v - q • (t, t)) - f v)‖) ≤
      (2 * ∫ v : RealPlane, ‖f v‖) * |standardBump q| := by sorry
