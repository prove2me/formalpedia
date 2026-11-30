-- Prove2me | Theorems.hex_99.hex_71.Thm_Auto_aux_uniPairK_even
-- name    : Auto.aux_uniPairK_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:25.274743+00:00
-- url     : https://prove2.me/theorems/9971ff3c-924b-4cd1-8515-0f62f6daf0f0
-- title:
--   Auto: aux uni Pair K even
-- statement:
--   The Auto construction uses the aux uni Pair K even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L312-L313
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L312-L313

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

theorem Auto.aux_uniPairK_even (x : ℝ) : aux_uniPairK (-x) = aux_uniPairK x := by sorry
