-- Prove2me | Theorems.hex_98.hex_3b.Thm_Auto_aux_rpow_neg_half_mul_sqrt
-- name    : Auto.aux_rpow_neg_half_mul_sqrt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:06:28.022866+00:00
-- url     : https://prove2.me/theorems/983b2360-da57-550e-8ebf-a24973a799f9
-- title:
--   Auto: aux rpow neg half mul sqrt
-- statement:
--   The Auto construction uses the aux rpow neg half mul sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4023-L4026
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4023-L4026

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

theorem Auto.aux_rpow_neg_half_mul_sqrt (g : ℝ) (hg : 0 < g) :
    g ^ (-(1 / 2 : ℝ)) * Real.sqrt g = 1 := by sorry
