-- Prove2me | Theorems.hex_87.hex_43.Thm_Kyprianou_Ch10_ProgenyClock_stopped_encoded_law_transfers_local_live_bounds
-- name    : Kyprianou.Ch10.ProgenyClock.stopped_encoded_law_transfers_local_live_bounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:50:03.271565+00:00
-- url     : https://prove2.me/theorems/87438427-7926-5d42-b88b-277bcab10329
-- title:
--   The stopped encoded path law transfers bounds on finite live windows
-- statement:
--   The compact upper bound is measurable using integer windows and rational observations, and right-visible exceedances recover the all-times bound.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.stopped_encoded_law_transfers_local_live_bounds {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) (R : Measure D)
    (F : Ω → ℝ≥0 → ℝ × ℝ) (G : D → ℝ≥0 → ℝ × ℝ)
    (hF : AEMeasurable F P) (hG : AEMeasurable G R)
    (hMap : P.map F = R.map G)
    (hBound : ∀ᵐ w ∂R, ∀ n : ℕ, ∃ M : ℕ, ∀ t : ℝ≥0,
      t ≤ (n : ℝ≥0) → (G w t).2 = 0 → (G w t).1 ≤ (M : ℝ))
    (hVisible : ∀ᵐ w ∂P, ∀ (m : ℕ) (t : ℝ≥0) (a : ℝ≥0∞),
      (F w t).2 = 0 → (m : ℝ) < (F w t).1 → (t : ℝ≥0∞) < a →
        ∃ q : ℚ, (Real.toNNReal (q : ℝ) : ℝ≥0∞) < a ∧
          (F w (Real.toNNReal (q : ℝ))).2 = 0 ∧
          (m : ℝ) < (F w (Real.toNNReal (q : ℝ))).1) :
    ∀ᵐ w ∂P, ∀ b : ℝ≥0, ∃ M : ℕ, ∀ t : ℝ≥0, t ≤ b →
      (F w t).1 ≤ (M : ℝ) ∨ (F w t).2 ≠ 0 := by sorry
