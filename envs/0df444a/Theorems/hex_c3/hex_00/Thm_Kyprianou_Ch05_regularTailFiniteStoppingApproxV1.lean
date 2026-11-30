-- Prove2me | Theorems.hex_c3.hex_00.Thm_Kyprianou_Ch05_regularTailFiniteStoppingApproxV1
-- name    : Kyprianou.Ch05.regularTailFiniteStoppingApproxV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:11:17.767059+00:00
-- url     : https://prove2.me/theorems/c300803b-069e-510c-9ca5-b482b951f93c
-- title:
--   Regular tail clocks admit finite stopping approximations
-- statement:
--   Finite minima of sufficiently many tail clocks, capped by reciprocal natural numbers, eventually agree with an actual tail clock almost surely.
-- source:
--   Bretagnolle (1971), Lemma 1; Kyprianou (2006), Exercise 5.9

import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.regularTailFiniteStoppingApproxV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (T : ℕ → Ω → WithTop ℝ≥0) (hT : ∀ j, IsStoppingTime F (T j))
    (hz : ∀ n, ∀ᵐ w ∂P, (⨅ j : ℕ, T (n + j) w) = 0) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0,
      (∀ n, IsStoppingTime F (τ n)) ∧
      (∀ n w, τ n w ≤ ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : WithTop ℝ≥0)) ∧
      (∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop, ∃ j : ℕ, n ≤ j ∧ τ n w = T j w) := by sorry
