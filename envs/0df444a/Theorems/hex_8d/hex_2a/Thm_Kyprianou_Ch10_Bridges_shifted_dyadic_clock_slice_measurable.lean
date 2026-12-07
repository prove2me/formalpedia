-- Prove2me | Theorems.hex_8d.hex_2a.Thm_Kyprianou_Ch10_Bridges_shifted_dyadic_clock_slice_measurable
-- name    : Kyprianou.Ch10.Bridges.shifted_dyadic_clock_slice_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:06:47.592498+00:00
-- url     : https://prove2.me/theorems/8d2a862e-c955-5781-822f-51e82c6d0cd6
-- title:
--   Shifted dyadic clock slices are measurable at their observation times
-- statement:
--   Express each slice as a difference of two threshold events, both strictly before the observation time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Function
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.shifted_dyadic_clock_slice_measurable
    {Ω : Type*} (F : ℝ≥0 → MeasurableSpace Ω) (hF : Monotone F)
    (σ : Ω → ℝ≥0∞)
    (hσ : ∀ t : ℝ≥0, MeasurableSet[F t] {w | σ w < (t : ℝ≥0∞)})
    (N : ℝ≥0) (n j : ℕ) :
    MeasurableSet[F (((j : ℝ≥0) + 1) / (2 : ℝ≥0)^n)]
      ({w | σ w ≤ (N : ℝ≥0∞)} ∩
        {w | Nat.ceil ((σ w).toNNReal * (2 : ℝ≥0)^n) = j}) := by sorry
