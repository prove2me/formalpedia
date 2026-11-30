-- Prove2me | Theorems.hex_85.hex_fc.Thm_Kyprianou_Ch05_positiveGridHitsIntervalV1
-- name    : Kyprianou.Ch05.positiveGridHitsIntervalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:07:57.645055+00:00
-- url     : https://prove2.me/theorems/85fc8bc1-bc1e-416e-a7f4-443f59d48166
-- title:
--   A sufficiently fine positive grid crosses an interior interval
-- statement:
--   The first grid point strictly above a is floor(a/r)+1; it lies within distance r of a and therefore below b and before k.
-- source:
--   Bretagnolle (1971), Theorem 3; deterministic grid argument adapted to null closed path ranges.

import Mathlib
open MeasureTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveGridHitsIntervalV1
    (a b r : ℝ) (ha : 0 < a) (hab : a < b)
    (hr : 0 < r) (hmesh : r < b - a)
    (k : ℕ) (hk : b ≤ (k : ℝ) * r) :
    ∃ j : ℕ, 0 < j ∧ j < k ∧ a < (j : ℝ) * r ∧ (j : ℝ) * r < b := by sorry
