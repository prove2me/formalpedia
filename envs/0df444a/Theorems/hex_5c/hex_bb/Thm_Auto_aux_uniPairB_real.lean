-- Prove2me | Theorems.hex_5c.hex_bb.Thm_Auto_aux_uniPairB_real
-- name    : Auto.aux_uniPairB_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:08.935492+00:00
-- url     : https://prove2.me/theorems/5cbbdec0-e13c-4671-a9be-980a91046056
-- title:
--   Auto: aux uni Pair B real
-- statement:
--   The Auto construction uses the aux uni Pair B real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L533-L541
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L533-L541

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

theorem Auto.aux_uniPairB_real (x : ℝ) :
    ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧ aux_uniPairB x = r := by sorry
