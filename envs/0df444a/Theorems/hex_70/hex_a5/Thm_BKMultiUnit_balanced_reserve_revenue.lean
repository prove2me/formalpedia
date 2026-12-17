-- Prove2me | Theorems.hex_70.hex_a5.Thm_BKMultiUnit_balanced_reserve_revenue
-- name    : BKMultiUnit.balanced_reserve_revenue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:01:11.220637+00:00
-- url     : https://prove2.me/theorems/70a59d76-a007-5576-bf6f-1ac08d1bf0c9
-- title:
--   Balanced-market revenue at a fixed reserve
-- statement:
--   Suppose each of $n$ buyers draws a value independently from a probability law $F$ and the seller has $n$ units. With reserve $r$, expected revenue is
--   $$
--   n\max(r,0)\Pr_{V\sim F}[V\ge r].
--   $$
--   For a nonnegative reserve this is $n$ times the posted-price revenue from one buyer. The positive part implements the zero payment floor of the allocation rule.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, Lemma 2.1, p. 9, balanced-market specialization and the normalization in the proof of Theorem 3.2, p. 46.

import Definitions.hex_5f.hex_e7.Def_BKMultiUnit_revOPTWith

open MeasureTheory
open scoped ENNReal

theorem BKMultiUnit.balanced_reserve_revenue (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (r : ℝ) :
    revOPTWith n n μ r = (n : ℝ≥0∞) * (ENNReal.ofReal r * μ (Set.Ici r)) := by sorry
