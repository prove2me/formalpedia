-- Prove2me | Theorems.hex_58.hex_14.Thm_Kyprianou_Ch09_Games_boundedDominatedSubmartingaleStoppingV1
-- name    : Kyprianou.Ch09.Games.boundedDominatedSubmartingaleStoppingV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:43:28.633418+00:00
-- url     : https://prove2.me/theorems/5814f682-7fb7-5543-bee5-a3bc2038e058
-- title:
--   Bounded sampling of a dominated right-continuous submartingale
-- statement:
--   For a real-valued right-continuous submartingale dominated uniformly in time by an integrable envelope, the expected value at a bounded stopping time is at least the initial expectation.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_bc.hex_67.Thm_Kyprianou_Ch09_gridOptionalBoundV1
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_3b.hex_a4.Thm_AvramDividend_Classical_dyadic_ceiling_index_sublevel_measurable

open MeasureTheory Filter Set Topology
open scoped NNReal Topology
set_option autoImplicit false

/-- A single integrable envelope upgrades the nonnegative Fatou argument
to both signs of the continuous-time bounded optional sampling inequality. -/

theorem Kyprianou.Ch09.Games.boundedDominatedSubmartingaleStoppingV1 {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (Z : ℝ≥0 → Ω → ℝ) (hZ : Submartingale Z F P)
    (hr : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => Z s w) (Ici t) t)
    (B : Ω → ℝ) (hB : Integrable B P)
    (hdom : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ‖Z t w‖ ≤ B w)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) (T : ℝ≥0)
    (hT : ∀ w, τ w ≤ T) :
    (∫ w, Z 0 w ∂P) ≤ ∫ w, Z (τ w) w ∂P := by sorry
