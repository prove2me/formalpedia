-- Prove2me | Theorems.hex_9c.hex_e7.Thm_Auto_aux_uniPairProfile_smooth
-- name    : Auto.aux_uniPairProfile_smooth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:10:54.381636+00:00
-- url     : https://prove2.me/theorems/9ce7158c-465c-582e-84e8-44f1065a73c6
-- title:
--   Auto: aux uni Pair Profile smooth
-- statement:
--   The Auto construction uses the aux uni Pair Profile smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L372-L375
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L372-L375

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

theorem Auto.aux_uniPairProfile_smooth :
    ContDiff ℝ (⊤ : ℕ∞) aux_uniPairProfile := by sorry
