-- Prove2me | Theorems.hex_97.hex_11.Thm_Auto_aux_standardBump_memW0
-- name    : Auto.aux_standardBump_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:10:03.507654+00:00
-- url     : https://prove2.me/theorems/9711b677-c17b-54f0-a97e-851701ae8286
-- title:
--   Auto: aux standard Bump mem W0
-- statement:
--   The unscaled standard bump belongs to `W₀`; derived from its positive rescalings.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L435-L438
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L435-L438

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

theorem Auto.aux_standardBump_memW0 : MemW0 standardBump := by sorry
