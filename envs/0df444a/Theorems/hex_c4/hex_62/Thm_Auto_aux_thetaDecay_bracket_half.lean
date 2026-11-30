-- Prove2me | Theorems.hex_c4.hex_62.Thm_Auto_aux_thetaDecay_bracket_half
-- name    : Auto.aux_thetaDecay_bracket_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:03:02.733047+00:00
-- url     : https://prove2.me/theorems/c4622c19-c4d4-4025-9f7a-3dd1202dbb22
-- title:
--   Auto: aux theta Decay bracket half
-- statement:
--   The Auto construction uses the aux theta Decay bracket half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1908-L1918
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1908-L1918

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section

theorem Auto.aux_thetaDecay_bracket_half (u : ℝ) :
    bracketBump (u / 2) ≤ 2 * bracketBump u := by sorry
