-- Prove2me | Theorems.hex_d0.hex_af.Thm_Auto_quarter_height_tsum
-- name    : Auto.quarter_height_tsum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:34:10.062751+00:00
-- url     : https://prove2.me/theorems/d0af35a0-6e74-4ea4-b6ed-a151b80d5130
-- title:
--   Auto: quarter height tsum
-- statement:
--   The Auto construction uses the quarter height tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L859-L920
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L859-L920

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

theorem Auto.quarter_height_tsum (C : ℝ) (hC : 0 ≤ C) :
    (∑' h : ℕ, ENNReal.ofReal (C * Real.rpow 2 (-((h : ℝ) / 4)))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 3 * C) := by sorry
