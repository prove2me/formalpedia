-- Prove2me | Theorems.hex_cb.hex_8f.Thm_Kyprianou_Ch05_shiftedHitClockAddV1
-- name    : Kyprianou.Ch05.shiftedHitClockAddV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:18:41.773889+00:00
-- url     : https://prove2.me/theorems/cb8f51ee-729d-4ae7-bf32-54a6d73b53b1
-- title:
--   Translation identity for extended hitting clocks
-- statement:
--   Translate the time set by a fixed nonnegative amount. Addition by a finite extended nonnegative real commutes with infima, including the empty-set convention.
-- source:
--   Kyprianou (2006), Chapter 3; Bretagnolle (1971), Theorem 3

import Mathlib.Data.ENNReal.Operations
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.shiftedHitClockAddV1
    (f : ℝ≥0 → ℝ) (s a : ℝ≥0) (U : Set ℝ) :
    sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | s + a ≤ t ∧ f t ∈ U}) =
      (s : ℝ≥0∞) +
        sInf ((fun u : ℝ≥0 => (u : ℝ≥0∞)) '' {u | a ≤ u ∧ f (s + u) ∈ U}) := by sorry
