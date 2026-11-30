-- Prove2me | Theorems.hex_6a.hex_be.Thm_Auto_aux_uniPairTrig_profiles_deriv_bound
-- name    : Auto.aux_uniPairTrig.profiles_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:47.477444+00:00
-- url     : https://prove2.me/theorems/6abe4a8c-baf4-4961-b48a-baf99e43c533
-- title:
--   aux uni Pair Trig: profiles deriv bound
-- statement:
--   The aux uni Pair Trig construction uses the profiles deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L874-L921
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L874-L921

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

theorem Auto.aux_uniPairTrig.profiles_deriv_bound {H : ℝ → ℝ} (hH : ContDiff ℝ 3 H)
    (hH1 : ∀ x, ‖iteratedDeriv 1 H x‖ ≤ 8)
    (hH2 : ∀ x, ‖iteratedDeriv 2 H x‖ ≤ 128)
    (hH3 : ∀ x, ‖iteratedDeriv 3 H x‖ ≤ 4096) (x : ℝ) :
    (∀ m : ℕ, 1 ≤ m → m ≤ 3 → ‖iteratedDeriv m (A H) x‖ ≤ 2 ^ 15) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ 3 → ‖iteratedDeriv m (B H) x‖ ≤ 2 ^ 15) := by sorry
