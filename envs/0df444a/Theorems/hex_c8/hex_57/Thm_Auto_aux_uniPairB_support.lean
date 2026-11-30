-- Prove2me | Theorems.hex_c8.hex_57.Thm_Auto_aux_uniPairB_support
-- name    : Auto.aux_uniPairB_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:57:39.098129+00:00
-- url     : https://prove2.me/theorems/c8574032-4051-5d28-86a3-897503e2bb4b
-- title:
--   Auto: aux uni Pair B support
-- statement:
--   The Auto construction uses the aux uni Pair B support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L557-L569
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L557-L569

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

theorem Auto.aux_uniPairB_support : Function.support aux_uniPairB ⊆ Set.Icc (-1 : ℝ) 1 := by sorry
