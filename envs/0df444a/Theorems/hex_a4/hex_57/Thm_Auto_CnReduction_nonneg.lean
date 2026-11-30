-- Prove2me | Theorems.hex_a4.hex_57.Thm_Auto_CnReduction_nonneg
-- name    : Auto.CnReduction_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:25:06.471501+00:00
-- url     : https://prove2.me/theorems/a457698e-c34e-4a0f-92e0-aca113e14d09
-- title:
--   Auto: Cn Reduction nonneg
-- statement:
--   The Auto construction uses the Cn Reduction nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L507-L509
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L507-L509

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

theorem Auto.CnReduction_nonneg : 0 ≤ C_nReduction := by sorry
