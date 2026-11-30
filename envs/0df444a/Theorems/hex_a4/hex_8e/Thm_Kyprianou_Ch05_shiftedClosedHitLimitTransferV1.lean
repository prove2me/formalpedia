-- Prove2me | Theorems.hex_a4.hex_8e.Thm_Kyprianou_Ch05_shiftedClosedHitLimitTransferV1
-- name    : Kyprianou.Ch05.shiftedClosedHitLimitTransferV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:23:59.951618+00:00
-- url     : https://prove2.me/theorems/a48ee7c6-175c-5339-9b01-cb9b7300d1ab
-- title:
--   Transfer of delayed closed hitting limits to the relative clock
-- statement:
--   A common finite translation cancels from the equality between a supremum of open-neighbourhood hitting clocks and the closed hitting clock.
-- source:
--   Kyprianou (2006), Chapter 3; Bretagnolle (1971), Theorem 3

import Mathlib.Data.ENNReal.Operations
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.shiftedClosedHitLimitTransferV1 (f : ℝ≥0 → ℝ) (s a : ℝ≥0) (x : ℝ)
    (hadd : ∀ U : Set ℝ,
      sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | s + a ≤ t ∧ f t ∈ U}) =
        (s : ℝ≥0∞) +
        sInf ((fun u : ℝ≥0 => (u : ℝ≥0∞)) '' {u | a ≤ u ∧ f (s + u) ∈ U}))
    (hlim : (⨆ n : ℕ, sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) ''
      {t | s + a ≤ t ∧ f t ∈ Metric.thickening (1 / ((n : ℝ) + 1)) {x}})) =
        sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | s + a ≤ t ∧ f t = x})) :
    (⨆ n : ℕ, sInf ((fun u : ℝ≥0 => (u : ℝ≥0∞)) ''
      {u | a ≤ u ∧ f (s + u) ∈ Metric.thickening (1 / ((n : ℝ) + 1)) {x}})) =
      sInf ((fun u : ℝ≥0 => (u : ℝ≥0∞)) '' {u | a ≤ u ∧ f (s + u) = x}) := by sorry
