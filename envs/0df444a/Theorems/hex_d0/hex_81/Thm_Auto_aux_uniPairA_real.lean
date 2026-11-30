-- Prove2me | Theorems.hex_d0.hex_81.Thm_Auto_aux_uniPairA_real
-- name    : Auto.aux_uniPairA_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:15.837185+00:00
-- url     : https://prove2.me/theorems/d081b1d0-6e2c-4a61-8083-fc0852904fe0
-- title:
--   Auto: aux uni Pair A real
-- statement:
--   The Auto construction uses the aux uni Pair A real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L522-L531
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L522-L531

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

theorem Auto.aux_uniPairA_real (x : ℝ) :
    ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧ aux_uniPairA x = r := by sorry
