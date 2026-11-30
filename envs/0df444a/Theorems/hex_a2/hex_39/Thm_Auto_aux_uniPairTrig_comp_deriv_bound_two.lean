-- Prove2me | Theorems.hex_a2.hex_39.Thm_Auto_aux_uniPairTrig_comp_deriv_bound_two
-- name    : Auto.aux_uniPairTrig.comp_deriv_bound_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:38.249398+00:00
-- url     : https://prove2.me/theorems/a239e5b7-6b50-4429-aa44-986a46fbf8e3
-- title:
--   aux uni Pair Trig: comp deriv bound two
-- statement:
--   The aux uni Pair Trig construction uses the comp deriv bound two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L762-L801
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L762-L801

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

theorem Auto.aux_uniPairTrig.comp_deriv_bound_two (g H : ℝ → ℝ)
    (hg : ContDiff ℝ 2 g) (hH : ContDiff ℝ 2 H)
    (hg2 : ∀ q : ℕ, q ≤ 2 → ∀ x, ‖iteratedDeriv q g x‖ ≤ 1)
    (hH1 : ∀ x, ‖iteratedDeriv 1 H x‖ ≤ 8)
    (hH2 : ∀ x, ‖iteratedDeriv 2 H x‖ ≤ 128) (x : ℝ) :
    ‖iteratedDeriv 2 (g ∘ u H) x‖ ≤ 9216 / 25 := by sorry
