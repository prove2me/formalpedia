-- Prove2me | Theorems.hex_76.hex_d7.Thm_RefractedLevy2010_Bridges_monotoneNonnegativeIntervals
-- name    : RefractedLevy2010.Bridges.monotoneNonnegativeIntervals
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:52:20.325509+00:00
-- url     : https://prove2.me/theorems/76d77a6f-fae0-5cbc-9cbc-3867575c2211
-- title:
--   Interval integral facts for scale functions
-- statement:
--   Use monotonicity and measurability for bounds on compact intervals; discard the negative half-line using support.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
noncomputable section

theorem RefractedLevy2010.Bridges.monotoneNonnegativeIntervals (W : ℝ → ℝ) (hW : Measurable W) (hm : Monotone W)
    (hn : ∀ x, 0 ≤ W x) (h0 : ∀ x < 0, W x = 0) :
    (∀ a b : ℝ, IntervalIntegrable W volume a b) ∧
    (∀ a b : ℝ, a ≤ 0 → 0 ≤ b → (∫ y in a..b,W y) = ∫ y in (0 : ℝ)..b,W y)  := by sorry
