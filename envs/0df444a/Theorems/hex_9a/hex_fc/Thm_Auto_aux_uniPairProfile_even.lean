-- Prove2me | Theorems.hex_9a.hex_fc.Thm_Auto_aux_uniPairProfile_even
-- name    : Auto.aux_uniPairProfile_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:20.450819+00:00
-- url     : https://prove2.me/theorems/9afcc50a-e7de-5f3b-9fe6-c935e5ada42e
-- title:
--   Auto: aux uni Pair Profile even
-- statement:
--   The Auto construction uses the aux uni Pair Profile even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L366-L370
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L366-L370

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

theorem Auto.aux_uniPairProfile_even (x : ℝ) :
    aux_uniPairProfile (-x) = aux_uniPairProfile x := by sorry
