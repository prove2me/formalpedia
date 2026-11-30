-- Prove2me | Theorems.hex_a1.hex_59.Thm_Auto_aux_uniPairPhaseThree_bound
-- name    : Auto.aux_uniPairPhaseThree_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:44:57.23135+00:00
-- url     : https://prove2.me/theorems/a1598cd3-7eba-56b4-913b-988434d6b9f5
-- title:
--   Auto: aux uni Pair Phase Three bound
-- statement:
--   The Auto construction uses the aux uni Pair Phase Three bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L688-L695
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L688-L695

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

theorem Auto.aux_uniPairPhaseThree_bound (x : ℝ) : |aux_uniPairPhaseThree x| ≤ 8192 := by sorry
