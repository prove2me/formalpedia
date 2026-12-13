-- Prove2me | Theorems.hex_d4.hex_a7.Thm_RefractedLevy2010_Bridges_inclusiveEntranceClock
-- name    : RefractedLevy2010.Bridges.inclusiveEntranceClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:10:11.905864+00:00
-- url     : https://prove2.me/theorems/d4a758f3-adbe-51cd-9b65-401d952de44f
-- title:
--   Open-set entrance clocks may include zero
-- statement:
--   If a path starts inside the open set, right continuity gives positive entrance times arbitrarily close to zero.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.inclusiveEntranceClock (f : ℝ≥0 → ℝ) (A : Set ℝ) (hA : IsOpen A)
    (hR : ContinuousWithinAt f (Ici 0) 0) :
    (⨅ t : ℝ≥0, ⨅ (_ : 0 < t ∧ f t ∈ A), (t : ℝ≥0∞)) =
      ⨅ t : ℝ≥0, ⨅ (_ : f t ∈ A), (t : ℝ≥0∞)  := by sorry
