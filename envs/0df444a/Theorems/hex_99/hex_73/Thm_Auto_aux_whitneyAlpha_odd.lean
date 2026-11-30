-- Prove2me | Theorems.hex_99.hex_73.Thm_Auto_aux_whitneyAlpha_odd
-- name    : Auto.aux_whitneyAlpha_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:34:06.415065+00:00
-- url     : https://prove2.me/theorems/9973618f-0b0c-595b-b7bf-a0fb6daa4e73
-- title:
--   Auto: aux whitney Alpha odd
-- statement:
--   The Auto construction uses the aux whitney Alpha odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3802-L3807
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3802-L3807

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

theorem Auto.aux_whitneyAlpha_odd (a : ℤ → ℝ) (j : ℤ) :
    aux_whitneyAlpha a (2 * j + 1) = (2 : ℝ) ^ (5 : ℤ) * a j := by sorry
