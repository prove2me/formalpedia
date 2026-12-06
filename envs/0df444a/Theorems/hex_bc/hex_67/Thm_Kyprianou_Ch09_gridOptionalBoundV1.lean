-- Prove2me | Theorems.hex_bc.hex_67.Thm_Kyprianou_Ch09_gridOptionalBoundV1
-- name    : Kyprianou.Ch09.gridOptionalBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:30:02.860811+00:00
-- url     : https://prove2.me/theorems/bc670c93-7e71-59ba-be2f-e95ac7ee030b
-- title:
--   Optional sampling on a bounded deterministic grid
-- statement:
--   A real continuous-time supermartingale sampled on a monotone deterministic natural-index grid has a finite stopped integrable value bounded in expectation by its initial value.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Filter Set Topology
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch09.gridOptionalBoundV1 {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (Z : ℝ≥0 → Ω → ℝ) (hZ : Supermartingale Z F P)
    (t : ℕ → ℝ≥0) (ht : Monotone t) (h0 : t 0 = 0)
    (ρ : Ω → ℕ) (N : ℕ) (hN : ∀ w, ρ w ≤ N)
    (hρ : ∀ k, MeasurableSet[F (t k)] {w | ρ w ≤ k}) :
    Integrable (fun w => Z (t (ρ w)) w) P ∧
      (∫ w, Z (t (ρ w)) w ∂P) ≤ ∫ w, Z 0 w ∂P := by sorry
