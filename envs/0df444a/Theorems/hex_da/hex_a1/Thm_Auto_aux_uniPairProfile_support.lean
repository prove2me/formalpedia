-- Prove2me | Theorems.hex_da.hex_a1.Thm_Auto_aux_uniPairProfile_support
-- name    : Auto.aux_uniPairProfile_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:37.079995+00:00
-- url     : https://prove2.me/theorems/daa17e36-c321-4419-9abb-5b05caa556cb
-- title:
--   Auto: aux uni Pair Profile support
-- statement:
--   The Auto construction uses the aux uni Pair Profile support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L329-L338
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L329-L338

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

theorem Auto.aux_uniPairProfile_support :
    Function.support aux_uniPairProfile ⊆ Set.Icc (-1 : ℝ) 1 := by sorry
