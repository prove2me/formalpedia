-- Prove2me | Theorems.hex_d3.hex_96.Thm_Kyprianou_Ch09_boundedAEStoppedEvaluationV1
-- name    : Kyprianou.Ch09.boundedAEStoppedEvaluationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:29:27.234136+00:00
-- url     : https://prove2.me/theorems/d39618a2-10ea-437d-b405-9a9b421ae699
-- title:
--   Bounded stopping preserves almost-sure measurability of right-continuous evaluation
-- statement:
--   At any bounded stopping time the evaluation of an almost surely right-continuous process with almost-surely measurable deterministic-time sections is almost-surely measurable.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_68.hex_cd.Thm_AvramDividend_Classical_bounded_stopping_dyadic_grid_approximation

open MeasureTheory Filter Set Topology
open scoped NNReal Topology BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch09.boundedAEStoppedEvaluationV1 {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, AEMeasurable (X t) P)
    (hr : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) (T : ℝ≥0)
    (hT : ∀ w, τ w ≤ T) : AEMeasurable (fun w => X (τ w) w) P := by sorry
