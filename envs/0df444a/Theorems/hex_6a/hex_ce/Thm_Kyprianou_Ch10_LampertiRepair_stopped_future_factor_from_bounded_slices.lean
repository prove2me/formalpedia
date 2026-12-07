-- Prove2me | Theorems.hex_6a.hex_ce.Thm_Kyprianou_Ch10_LampertiRepair_stopped_future_factor_from_bounded_slices
-- name    : Kyprianou.Ch10.LampertiRepair.stopped_future_factor_from_bounded_slices
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:32:53.418841+00:00
-- url     : https://prove2.me/theorems/6acea11a-b71b-5b31-8051-869c3c3b3517
-- title:
--   Bounded stopped future factors give the factor at a finite extended clock
-- statement:
--   The capped future agrees on each finite slice; exhaust the finite event and preserve the common future law by continuity from below.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal NNReal

theorem Kyprianou.Ch10.LampertiRepair.stopped_future_factor_from_bounded_slices {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    (P : Measure Ω) [IsFiniteMeasure P] (Q : Measure V) [IsProbabilityMeasure Q]
    (θ : Ω → ℝ≥0∞) (hθ : Measurable θ)
    (A : Set Ω) (hA : MeasurableSet A)
    (W : ℕ → Ω → V) (w : Ω → V) (hW : ∀ n, Measurable (W n))
    (hAgree : ∀ (n : ℕ) v, θ v ≤ (n : ℝ≥0∞) → W n v = w v)
    (hJoint : ∀ n : ℕ,
      let B := A ∩ {v | θ v ≤ (n : ℝ≥0∞)}
      P.map (fun v => (B.indicator (fun _ : Ω => (1 : ℝ)) v,W n v)) =
        (P.map (B.indicator (fun _ : Ω => (1 : ℝ)))).prod Q) :
    ∀ C : Set V, MeasurableSet C →
      P ((A ∩ {v | θ v ≠ ⊤}) ∩ w ⁻¹' C) = P (A ∩ {v | θ v ≠ ⊤}) * Q C := by sorry
