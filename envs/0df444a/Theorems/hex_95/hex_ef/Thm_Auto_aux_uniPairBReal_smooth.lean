-- Prove2me | Theorems.hex_95.hex_ef.Thm_Auto_aux_uniPairBReal_smooth
-- name    : Auto.aux_uniPairBReal_smooth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:46.521277+00:00
-- url     : https://prove2.me/theorems/95ef6352-ccf5-40f2-90ab-a79987c562b2
-- title:
--   Auto: aux uni Pair BReal smooth
-- statement:
--   The Auto construction uses the aux uni Pair BReal smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L497-L498
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L497-L498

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

theorem Auto.aux_uniPairBReal_smooth : ContDiff ℝ (⊤ : ℕ∞) aux_uniPairBReal := by sorry
