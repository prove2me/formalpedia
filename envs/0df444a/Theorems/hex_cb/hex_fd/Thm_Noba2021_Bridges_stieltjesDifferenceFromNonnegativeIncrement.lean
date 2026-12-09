-- Prove2me | Theorems.hex_cb.hex_fd.Thm_Noba2021_Bridges_stieltjesDifferenceFromNonnegativeIncrement
-- name    : Noba2021.Bridges.stieltjesDifferenceFromNonnegativeIncrement
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:54:11.981304+00:00
-- url     : https://prove2.me/theorems/cbfd9b57-5926-59a6-8524-17e6846b075c
-- title:
--   Stieltjes cash difference inherits inactivity of the larger regulator
-- statement:
--   The nonnegative monotone difference extends across the time-zero atom, and each flat interval or atom-free point of the larger regulator is also inactive for the difference.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.stieltjesDifferenceFromNonnegativeIncrement (A B : StieltjesFunction ℝ)
    (hA : ∀ t<0, A t=0) (hB : ∀ t<0, B t=0)
    (h0 : 0≤A 0-B 0)
    (hm : Monotone (fun u : ℝ≥0 => A u-B u)) :
    ∃ C : StieltjesFunction ℝ, (∀ t, C t=A t-B t) ∧ (∀ t<0,C t=0) ∧
      (∀ s t, s≤t → A t=A s → C t=C s) ∧
      (∀ t, A t=leftLim A t → C t=leftLim C t) := by sorry
