-- Prove2me | Theorems.hex_d7.hex_52.Thm_Auto_aux_uniPair_profiles_deriv_bound
-- name    : Auto.aux_uniPair_profiles_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:43.394483+00:00
-- url     : https://prove2.me/theorems/d7526759-b530-49fa-ac1b-03146490abc2
-- title:
--   Auto: aux uni Pair profiles deriv bound
-- statement:
--   The Auto construction uses the aux uni Pair profiles deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L965-L993
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/WindowsAndPairs.lean#L965-L993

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

theorem Auto.aux_uniPair_profiles_deriv_bound (m : ℕ) (hm : m ≤ 3) (x : ℝ) :
    ‖iteratedDeriv m aux_uniPairA x‖ ≤ C_uniPair ∧
      ‖iteratedDeriv m aux_uniPairB x‖ ≤ C_uniPair := by sorry
