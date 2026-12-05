-- Prove2me | Theorems.hex_a4.hex_c4.Thm_Kyprianou_Ch08_StageB_levyLowerBoundForcesNonnegativeMarginalsV1
-- name    : Kyprianou.Ch08.StageB.levyLowerBoundForcesNonnegativeMarginalsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:55:19.527191+00:00
-- url     : https://prove2.me/theorems/a4c4856c-20fa-5b6b-bb6b-0438979be6e0
-- title:
--   A common lower bound for Lévy marginals forces nonnegative increments
-- statement:
--   If every one-time marginal of a Lévy process is almost surely above one deterministic constant, every marginal is almost surely nonnegative.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology

theorem Kyprianou.Ch08.StageB.levyLowerBoundForcesNonnegativeMarginalsV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) (C : ℝ)
    (hbound : ∀ t, ∀ᵐ ω ∂P, C ≤ X t ω) :
    ∀ t, ∀ᵐ ω ∂P, 0 ≤ X t ω := by sorry
