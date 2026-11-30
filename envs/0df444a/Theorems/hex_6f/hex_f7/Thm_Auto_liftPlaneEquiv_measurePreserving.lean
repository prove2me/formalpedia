-- Prove2me | Theorems.hex_6f.hex_f7.Thm_Auto_liftPlaneEquiv_measurePreserving
-- name    : Auto.liftPlaneEquiv_measurePreserving
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:53:55.533128+00:00
-- url     : https://prove2.me/theorems/6ff719b5-afe1-53fb-b699-fffdc107195b
-- title:
--   Auto: lift Plane Equiv measure Preserving
-- statement:
--   The Auto construction uses the lift Plane Equiv measure Preserving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L454-L461
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L454-L461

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

theorem Auto.liftPlaneEquiv_measurePreserving :
    MeasurePreserving liftPlaneEquiv volume volume := by sorry
