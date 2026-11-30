-- Prove2me | Theorems.hex_82.hex_ec.Thm_Auto_aux_uniPairTrig_profiles_complex_deriv_bound
-- name    : Auto.aux_uniPairTrig.profiles_complex_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:31.52872+00:00
-- url     : https://prove2.me/theorems/82ec53e5-8c15-5541-aeff-8a5114f7c6ca
-- title:
--   aux uni Pair Trig: profiles complex deriv bound
-- statement:
--   The aux uni Pair Trig construction uses the profiles complex deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L923-L961
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L923-L961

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

theorem Auto.aux_uniPairTrig.profiles_complex_deriv_bound {H : ℝ → ℝ}
    (hH : ContDiff ℝ 4 H)
    (hH1 : ∀ x, ‖iteratedDeriv 1 H x‖ ≤ 8)
    (hH2 : ∀ x, ‖iteratedDeriv 2 H x‖ ≤ 128)
    (hH3 : ∀ x, ‖iteratedDeriv 3 H x‖ ≤ 4096)
    (m : ℕ) (hm : m ≤ 3) (x : ℝ) :
    ‖iteratedDeriv m (fun y => (A H y : ℂ)) x‖ ≤ 2 ^ 15 ∧
      ‖iteratedDeriv m (fun y => (B H y : ℂ)) x‖ ≤ 2 ^ 15 := by sorry
