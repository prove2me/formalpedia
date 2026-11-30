-- Prove2me | Theorems.hex_51.hex_f9.Thm_Kyprianou_Ch05_levyClosedRangeMeasurableGraphV1
-- name    : Kyprianou.Ch05.levyClosedRangeMeasurableGraphV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:02:49.683563+00:00
-- url     : https://prove2.me/theorems/51f91c25-51ca-42c5-84f5-1a71ce1b73c4
-- title:
--   Measurable closed range graph for a Levy process with null ranges
-- statement:
--   Choose a common measurable version of the Levy process and a dense sequence of observation times clamped to the horizon. The measurable countable closed-range graph has closed sections and agrees almost surely with the original path closure by right continuity. Nullity and inclusion follow.
-- source:
--   Bretagnolle (1971), Theorem 3; Kyprianou (2006), Exercise 5.9

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyClosedRangeMeasurableGraphV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hRange : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      volume (closure ((fun t => X t ω) '' Icc 0 T)) = 0)
    (T : ℝ≥0) :
    ∃ A : Set (Ω × ℝ), MeasurableSet A ∧
      (∀ ω, IsClosed (Prod.mk ω ⁻¹' A)) ∧
      (∀ᵐ ω ∂P, volume (Prod.mk ω ⁻¹' A) = 0) ∧
      (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, (ω, X t ω) ∈ A) := by sorry
