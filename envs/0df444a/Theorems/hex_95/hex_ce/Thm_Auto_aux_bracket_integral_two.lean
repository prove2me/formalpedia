-- Prove2me | Theorems.hex_95.hex_ce.Thm_Auto_aux_bracket_integral_two
-- name    : Auto.aux_bracket_integral_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:56:30.189459+00:00
-- url     : https://prove2.me/theorems/95ce818d-b606-500c-b36d-158101e708f1
-- title:
--   Auto: aux bracket integral two
-- statement:
--   The Auto construction uses the aux bracket integral two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1782-L1795
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1782-L1795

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

theorem Auto.aux_bracket_integral_two :
    (∫ x : ℝ, bracketBump x ^ 2) = 2 := by sorry
