-- Prove2me | Theorems.hex_d2.hex_cf.Thm_Auto_aux_standardBump_integral_one
-- name    : Auto.aux_standardBump_integral_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:22:44.71919+00:00
-- url     : https://prove2.me/theorems/d2cfe7df-1d29-5262-8829-51b7988f696d
-- title:
--   Auto: aux standard Bump integral one
-- statement:
--   The standard bump has total mass one.  This is used in the convolution-error identity.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L426-L432
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L426-L432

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

theorem Auto.aux_standardBump_integral_one :
    (∫ q : ℝ, standardBump q) = 1 := by sorry
