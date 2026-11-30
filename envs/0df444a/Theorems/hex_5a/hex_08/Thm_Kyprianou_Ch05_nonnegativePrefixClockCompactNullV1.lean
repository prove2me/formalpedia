-- Prove2me | Theorems.hex_5a.hex_08.Thm_Kyprianou_Ch05_nonnegativePrefixClockCompactNullV1
-- name    : Kyprianou.Ch05.nonnegativePrefixClockCompactNullV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:57:07.865077+00:00
-- url     : https://prove2.me/theorems/5a08c77d-57c3-4373-9541-d97144696443
-- title:
--   Compact null set covering cumulative sums of a nonnegative summable family
-- statement:
--   For each nonzero weight, the gap between the strict and closed cumulative sums has length w i. These open gaps are disjoint, lie in [0, total weight], and have total length equal to that interval. Every closed prefix sum avoids all gaps, so the compact complement covers all prefix values and is Lebesgue null.
-- source:
--   Kyprianou (2006), Exercise 5.9; deterministic variation clock argument.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.nonnegativePrefixClockCompactNullV1
    {ι : Type} [LinearOrder ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) :
    ∃ K : Set ℝ, IsCompact K ∧ volume K = 0 ∧
      ∀ t : ι, (∑' i, (Iic t).indicator w i) ∈ K := by sorry
