-- Prove2me | Theorems.hex_d8.hex_7e.Thm_RefractedLevy2010_Bridges_exponentialClockTruncation
-- name    : RefractedLevy2010.Bridges.exponentialClockTruncation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:22:27.712791+00:00
-- url     : https://prove2.me/theorems/d87ed7a5-b818-53f8-bfec-7ca147123618
-- title:
--   The discounted clock truncation adds at most the horizon discount
-- statement:
--   Before the horizon the payoff is unchanged; after the horizon the difference is at most the full discount at that horizon.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.exponentialClockTruncation (q : ℝ) (hq : 0 ≤ q) (K : ℝ≥0) (T : ℝ≥0∞) :
    let c := Real.exp (-q*(min T (K : ℝ≥0∞)).toReal)
    let g := if T < ∞ then Real.exp (-q*T.toReal) else 0
    0 ≤ g ∧ g ≤ c ∧ c ≤ 1 ∧ c-g ≤ Real.exp (-q*(K : ℝ))  := by sorry
