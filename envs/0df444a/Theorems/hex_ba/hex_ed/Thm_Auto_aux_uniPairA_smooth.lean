-- Prove2me | Theorems.hex_ba.hex_ed.Thm_Auto_aux_uniPairA_smooth
-- name    : Auto.aux_uniPairA_smooth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:04.714156+00:00
-- url     : https://prove2.me/theorems/baed307d-0500-492c-bcf4-97f3017727c0
-- title:
--   Auto: aux uni Pair A smooth
-- statement:
--   The Auto construction uses the aux uni Pair A smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L500-L502
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L500-L502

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

theorem Auto.aux_uniPairA_smooth : ContDiff ℝ (⊤ : ℕ∞) aux_uniPairA := by sorry
