-- Prove2me | Theorems.hex_73.hex_a8.Thm_RefractedLevy2010_Bridges_monotoneIntegralFeedbackStability
-- name    : RefractedLevy2010.Bridges.monotoneIntegralFeedbackStability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T09:56:56.673481+00:00
-- url     : https://prove2.me/theorems/73a8314d-8426-59fd-ad99-2f6d28abfd11
-- title:
--   Pathwise stability under monotone feedback
-- statement:
--   Two integral solutions with the same monotone feedback and nonnegative feedback strength differ by at most twice a uniform bound on the difference of their driving paths. This gives pathwise uniqueness when the drivers agree and controls the uniform approximation in Lemma 12.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Theorem 1 and Lemma 12.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set

theorem RefractedLevy2010.Bridges.monotoneIntegralFeedbackStability
    (f g u v rate : ℝ → ℝ) (hRate : Monotone rate)
    (δ T ε : ℝ) (hδ : 0 ≤ δ) (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (huI : ∀ a b, IntervalIntegrable (fun s => rate (u s)) volume a b)
    (hvI : ∀ a b, IntervalIntegrable (fun s => rate (v s)) volume a b)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, u t = f t - δ * ∫ s in (0 : ℝ)..t, rate (u s))
    (hv : ∀ t ∈ Icc (0 : ℝ) T, v t = g t - δ * ∫ s in (0 : ℝ)..t, rate (v s))
    (hfg : ∀ t ∈ Icc (0 : ℝ) T, |f t - g t| ≤ ε) :
    ∀ t ∈ Icc (0 : ℝ) T, |u t - v t| ≤ 2 * ε  := by sorry
