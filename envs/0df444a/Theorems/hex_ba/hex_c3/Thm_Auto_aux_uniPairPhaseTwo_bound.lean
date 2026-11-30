-- Prove2me | Theorems.hex_ba.hex_c3.Thm_Auto_aux_uniPairPhaseTwo_bound
-- name    : Auto.aux_uniPairPhaseTwo_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:39:30.110527+00:00
-- url     : https://prove2.me/theorems/bac31cf7-1655-5aa9-9010-d8c4b1c867d5
-- title:
--   Auto: aux uni Pair Phase Two bound
-- statement:
--   The Auto construction uses the aux uni Pair Phase Two bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L679-L686
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L679-L686

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section

theorem Auto.aux_uniPairPhaseTwo_bound (x : ℝ) : |aux_uniPairPhaseTwo x| ≤ 256 := by sorry
