-- Prove2me | Theorems.hex_6f.hex_80.Thm_Auto_aux_measurePreserving_diagonalShear
-- name    : Auto.aux_measurePreserving_diagonalShear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:52:58.261125+00:00
-- url     : https://prove2.me/theorems/6f805423-b323-53bf-a958-b37551458caa
-- title:
--   Auto: aux measure Preserving diagonal Shear
-- statement:
--   The diagonal shear preserves Lebesgue measure.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1669-L1674
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1669-L1674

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

theorem Auto.aux_measurePreserving_diagonalShear :
    MeasurePreserving (aux_diagonalShear : RealPlane → RealPlane) volume volume := by sorry
