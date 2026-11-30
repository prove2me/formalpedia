-- Prove2me | Theorems.hex_b2.hex_d9.Thm_Auto_aux_CincreaseDataReduction_nonneg
-- name    : Auto.aux_CincreaseDataReduction_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:25:41.951359+00:00
-- url     : https://prove2.me/theorems/b2d904f7-4b1b-409c-b2ea-9350e7208e8a
-- title:
--   Auto: aux Cincrease Data Reduction nonneg
-- statement:
--   The reduction increase-data constant is nonnegative.  This public form is
--   used when reduction constants are assembled in the final argument.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L527-L528
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L527-L528

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_CincreaseDataReduction_nonneg : 0 ≤ C_increaseDataReduction := by sorry
