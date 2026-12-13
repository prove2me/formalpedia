-- Prove2me | Theorems.hex_9c.hex_ea.Thm_RefractedLevy2010_Bridges_orderedFeedbackComparison
-- name    : RefractedLevy2010.Bridges.orderedFeedbackComparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:27:34.656291+00:00
-- url     : https://prove2.me/theorems/9ceaa0bd-cd73-5e03-bdda-6d9804668f82
-- title:
--   Pointwise larger monotone feedback gives a smaller solution on the same driver
-- statement:
--   Compare the continuous corrections by a last-crossing argument. Wherever the ordering is threatened, monotonicity forces the difference to move back.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set

theorem RefractedLevy2010.Bridges.orderedFeedbackComparison (F u v r s : ℝ → ℝ) (hr : Monotone r) (hrs : ∀ z, r z ≤ s z)
    (δ T : ℝ) (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (huI : ∀ a b, IntervalIntegrable (fun t => r (u t)) volume a b)
    (hvI : ∀ a b, IntervalIntegrable (fun t => s (v t)) volume a b)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, u t = F t - δ * ∫ y in (0 : ℝ)..t, r (u y))
    (hv : ∀ t ∈ Icc (0 : ℝ) T, v t = F t - δ * ∫ y in (0 : ℝ)..t, s (v y)) :
    ∀ t ∈ Icc 0 T, v t ≤ u t  := by sorry
