-- Prove2me | Theorems.hex_8c.hex_9d.Thm_Auto_aux_gaussian_mul_diag
-- name    : Auto.aux_gaussian_mul_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:36:28.334129+00:00
-- url     : https://prove2.me/theorems/8c9d6663-49de-50b2-bfed-c87b4dd33e47
-- title:
--   Auto: aux gaussian mul diag
-- statement:
--   The two identity-orientation Fourier factors combine into the diagonal scale.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1442-L1456
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1442-L1456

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

theorem Auto.aux_gaussian_mul_diag (a b x : ℝ) :
    (Auto.gaussian (a * x) *
      Auto.gaussian (b * (-x)) : ℂ) =
      (Auto.gaussian (Real.sqrt (a ^ 2 + b ^ 2) * x) : ℂ) := by sorry
