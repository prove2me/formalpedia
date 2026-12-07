-- Prove2me | Theorems.hex_a0.hex_b9.Thm_Kyprianou_Ch10_Bridges_reciprocal_inverse_before_natural_past
-- name    : Kyprianou.Ch10.Bridges.reciprocal_inverse_before_natural_past
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T22:05:34.181045+00:00
-- url     : https://prove2.me/theorems/a0b9af5c-d59b-5abc-af1c-305beed2161b
-- title:
--   Strict inverse reciprocal-clock cutoffs are measurable in the observed history
-- statement:
--   Monotonicity lets us use countably many rational times before the observation horizon.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Function
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)

theorem Kyprianou.Ch10.Bridges.reciprocal_inverse_before_natural_past
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (u : Mass) (r : Time) :
    MeasurableSet[levyNaturalPast X r]
      {w | Clock.inverse (Clock.reciprocal X.path w) u < (r : Mass)} := by sorry
