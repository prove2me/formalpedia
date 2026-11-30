-- Prove2me | Theorems.hex_c0.hex_ef.Thm_Auto_aux_standardBumpComplex_memW0
-- name    : Auto.aux_standardBumpComplex_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:18:59.98781+00:00
-- url     : https://prove2.me/theorems/c0ef277f-94dd-5864-90db-88d2eb9acd91
-- title:
--   Auto: aux standard Bump Complex mem W0
-- statement:
--   The complex standard bump is in the Wiener space.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3565-L3572
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3565-L3572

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

theorem Auto.aux_standardBumpComplex_memW0 : MemW0 (fun x : ℝ => (standardBump x : ℂ)) := by sorry
