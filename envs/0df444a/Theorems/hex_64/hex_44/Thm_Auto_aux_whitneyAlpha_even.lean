-- Prove2me | Theorems.hex_64.hex_44.Thm_Auto_aux_whitneyAlpha_even
-- name    : Auto.aux_whitneyAlpha_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:34:05.85232+00:00
-- url     : https://prove2.me/theorems/64444c4c-822d-505c-ac47-a760f4f11d76
-- title:
--   Auto: aux whitney Alpha even
-- statement:
--   The Auto construction uses the aux whitney Alpha even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3798-L3800
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3798-L3800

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

theorem Auto.aux_whitneyAlpha_even (a : ℤ → ℝ) (j : ℤ) :
    aux_whitneyAlpha a (2 * j) = (2 : ℝ) ^ (-5 : ℤ) * a j := by sorry
