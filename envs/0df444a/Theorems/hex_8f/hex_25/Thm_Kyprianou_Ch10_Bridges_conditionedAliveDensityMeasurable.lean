-- Prove2me | Theorems.hex_8f.hex_25.Thm_Kyprianou_Ch10_Bridges_conditionedAliveDensityMeasurable
-- name    : Kyprianou.Ch10.Bridges.conditionedAliveDensityMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:21:20.220701+00:00
-- url     : https://prove2.me/theorems/8f251480-1b49-5992-a7ff-255f521b88dd
-- title:
--   Measurability and natural-history representation of the finite-time alive density
-- statement:
--   Use measurable strict passage and the coordinate law to obtain a measurable Radon–Nikodym density, and evaluate the measure on every measurable natural-history event.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10.StageDConditioning

/-- The alive density is measurable on the original probability space,
and the finite-time alive measure integrates it on each natural-past event. -/

theorem Kyprianou.Ch10.Bridges.conditionedAliveDensityMeasurable {Ω : Type*} [MeasurableSpace Ω]
    (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω) (hX : Kyprianou.Ch10.Levy.HasLevyLaw X)
    (x t : Time) :
    Measurable (levyDensity X x t) ∧
    ∀ A : Set Ω, @MeasurableSet Ω (levyNaturalPast X t) A →
      levyAliveLawAt X x t A = ∫⁻ ω in A, levyDensity X x t ω ∂ X.law (x : ℝ) := by sorry
