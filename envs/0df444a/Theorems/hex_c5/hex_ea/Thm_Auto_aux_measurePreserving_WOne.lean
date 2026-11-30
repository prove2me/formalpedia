-- Prove2me | Theorems.hex_c5.hex_ea.Thm_Auto_aux_measurePreserving_WOne
-- name    : Auto.aux_measurePreserving_WOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:07:47.66538+00:00
-- url     : https://prove2.me/theorems/c5ea7909-68f5-531f-90f4-064b5200eda0
-- title:
--   Auto: aux measure Preserving WOne
-- statement:
--   The nontrivial `W₁` coordinate change preserves Lebesgue measure.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L703-L727
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/SandwichKernel.lean#L703-L727

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_measurePreserving_WOne :
    MeasurePreserving (aux_WOneContinuousLinearEquiv : RealPlane → RealPlane) volume volume := by sorry
