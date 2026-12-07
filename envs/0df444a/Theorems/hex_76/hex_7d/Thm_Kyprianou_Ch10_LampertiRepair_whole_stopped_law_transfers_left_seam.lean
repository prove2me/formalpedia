-- Prove2me | Theorems.hex_76.hex_7d.Thm_Kyprianou_Ch10_LampertiRepair_whole_stopped_law_transfers_left_seam
-- name    : Kyprianou.Ch10.LampertiRepair.whole_stopped_law_transfers_left_seam
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T17:48:24.263699+00:00
-- url     : https://prove2.me/theorems/767d6340-012e-5b22-9903-3dc9407f38b1
-- title:
--   The whole stopped law transfers measurable left seam tests
-- statement:
--   Express the left limit through countably many evaluations approaching the cut, so equality of mapped stopped laws transports those tests.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch10.LampertiRepair.whole_stopped_law_transfers_left_seam {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) (R : Measure D)
    (F : Ω → ℝ≥0 → ℝ × ℝ) (G : D → ℝ≥0 → ℝ × ℝ)
    (hF : AEMeasurable F P) (hG : AEMeasurable G R)
    (hLaw : P.map F = R.map G)
    (a : (ℝ≥0 → ℝ × ℝ) → ℝ≥0) (v : (ℝ≥0 → ℝ × ℝ) → ℝ)
    (ha : Measurable a) (hv : Measurable v)
    (B : Set (ℝ≥0 → ℝ × ℝ)) (hB : MeasurableSet B)
    (hRef : ∀ᵐ w ∂R, G w ∈ B → Tendsto (fun t => (G w t).1) (𝓝[<] (a (G w))) (𝓝 (v (G w))))
    (hRefRight : ∀ᵐ w ∂R, ∀ t < a (G w),
      ContinuousWithinAt (fun s => (G w s).1) (Ici t) t)
    (hSrcRight : ∀ᵐ w ∂P, ∀ t < a (F w),
      ContinuousWithinAt (fun s => (F w s).1) (Ici t) t) :
    ∀ᵐ w ∂P, F w ∈ B → Tendsto (fun t => (F w t).1) (𝓝[<] (a (F w))) (𝓝 (v (F w))) := by
  sorry
