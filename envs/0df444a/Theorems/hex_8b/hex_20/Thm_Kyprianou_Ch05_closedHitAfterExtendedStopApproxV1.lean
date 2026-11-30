-- Prove2me | Theorems.hex_8b.hex_20.Thm_Kyprianou_Ch05_closedHitAfterExtendedStopApproxV1
-- name    : Kyprianou.Ch05.closedHitAfterExtendedStopApproxV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:14:30.209116+00:00
-- url     : https://prove2.me/theorems/8b20b3da-b63e-4a03-a6d9-f1234e39ce0c
-- title:
--   Closed hitting after an extended cutoff equals the limit of open approximations
-- statement:
--   Shrink open neighbourhoods of a closed target after an arbitrary extended cutoff. The stopping times increase, and quasi-left continuity forces the limiting state into the closed target on the finite-limit event.
-- source:
--   Kyprianou (2006), Theorem 3.1 and Lemma 3.2

import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.closedHitAfterExtendedStopApproxV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (a : Ω → WithTop ℝ≥0) (B : Set ℝ) (hB : IsClosed B)
    (T : ℕ → Ω → WithTop ℝ≥0)
    (hT : ∀ n w, T n w = sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
      {t : ℝ≥0 | a w ≤ (t : WithTop ℝ≥0) ∧
        X t w ∈ Metric.thickening (1 / ((n : ℝ) + 1)) B}))
    (hStop : ∀ n, IsStoppingTime F (T n)) :
    ∀ᵐ w ∂P, (⨆ n, T n w) = sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
      {t : ℝ≥0 | a w ≤ (t : WithTop ℝ≥0) ∧ X t w ∈ B}) := by sorry
