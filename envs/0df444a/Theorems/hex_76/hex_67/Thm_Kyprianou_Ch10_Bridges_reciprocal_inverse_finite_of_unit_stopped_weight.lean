-- Prove2me | Theorems.hex_76.hex_67.Thm_Kyprianou_Ch10_Bridges_reciprocal_inverse_finite_of_unit_stopped_weight
-- name    : Kyprianou.Ch10.Bridges.reciprocal_inverse_finite_of_unit_stopped_weight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:50:07.603697+00:00
-- url     : https://prove2.me/theorems/7667c345-1e70-5d60-8669-c1081bd00eb7
-- title:
--   A unit forward population weight forces the conditioned reciprocal inverse clock to be finite
-- statement:
--   Apply one-sided stopped density transfer on increasing finite clock cutoffs. The stopped weight vanishes on the infinite clock event.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.reciprocal_inverse_finite_of_unit_stopped_weight {Ω : Type*} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x t : Time) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hD : ∀ (r : Time) (E : Set Ω), 0 < r → MeasurableSet[levyNaturalPast X r] E →
      Q E = ∫⁻ w in E, levyDensity X x r w ∂X.law (x : ℝ))
    (hMass : (∫⁻ w, ENNReal.ofReal ((lampertiForward X (fun _ => ⊤) w t).toReal / (x : ℝ))
        ∂X.law (x : ℝ)) = 1) :
    ∀ᵐ w ∂Q, Clock.inverse (Clock.reciprocal X.path w) (t : Mass) ≠ ⊤ := by
  sorry
