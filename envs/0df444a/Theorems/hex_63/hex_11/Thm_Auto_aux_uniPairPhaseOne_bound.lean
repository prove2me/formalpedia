-- Prove2me | Theorems.hex_63.hex_11.Thm_Auto_aux_uniPairPhaseOne_bound
-- name    : Auto.aux_uniPairPhaseOne_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:38:17.857156+00:00
-- url     : https://prove2.me/theorems/63110993-794d-5614-b59b-83847e8d430d
-- title:
--   Auto: aux uni Pair Phase One bound
-- statement:
--   The Auto construction uses the aux uni Pair Phase One bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L668-L677
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L668-L677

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

theorem Auto.aux_uniPairPhaseOne_bound (x : ℝ) : |aux_uniPairPhaseOne x| ≤ 16 := by sorry
