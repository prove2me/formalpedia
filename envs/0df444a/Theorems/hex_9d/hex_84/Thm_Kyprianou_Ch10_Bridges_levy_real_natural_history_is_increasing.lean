-- Prove2me | Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
-- name    : Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:09:24.550373+00:00
-- url     : https://prove2.me/theorems/9d84f9b0-39b0-5b56-838c-858ecb9727f7
-- title:
--   The original Lévy natural history is increasing and observes every past coordinate
-- statement:
--   A later path history projects measurably onto any earlier history. Coordinate evaluation before the cutoff therefore belongs to the original natural filtration.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.Process.Filtration

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing {Ω : Type*} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) :
    Monotone (levyNaturalPast X) ∧
    (∀ t, levyNaturalPast X t ≤ m) ∧
    ∀ r t : Time, r ≤ t → @Measurable Ω ℝ (levyNaturalPast X t) inferInstance (X.path r) := by sorry
