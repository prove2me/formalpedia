-- Prove2me | Theorems.hex_94.hex_22.Thm_Auto_aux_uniPairTrig_scale_iteratedDeriv_norm_le
-- name    : Auto.aux_uniPairTrig.scale_iteratedDeriv_norm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:26.569053+00:00
-- url     : https://prove2.me/theorems/94224de1-0ae2-5f04-a19e-6e2f67bfdbc0
-- title:
--   aux uni Pair Trig: scale iterated Deriv norm le
-- statement:
--   The aux uni Pair Trig construction uses the scale iterated Deriv norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L730-L740
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L730-L740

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
open Auto.aux_uniPairTrig

theorem Auto.aux_uniPairTrig.scale_iteratedDeriv_norm_le {H : ℝ → ℝ} (q : ℕ) (C : ℝ)
    (hH : ∀ x, ‖iteratedDeriv q H x‖ ≤ C) (x : ℝ) :
    ‖-(Real.pi / 2) * iteratedDeriv q H x‖ ≤ (8 / 5 : ℝ) * C := by sorry
