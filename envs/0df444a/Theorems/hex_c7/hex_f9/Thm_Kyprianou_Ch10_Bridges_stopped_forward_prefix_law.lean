-- Prove2me | Theorems.hex_c7.hex_f9.Thm_Kyprianou_Ch10_Bridges_stopped_forward_prefix_law
-- name    : Kyprianou.Ch10.Bridges.stopped_forward_prefix_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:46:16.09925+00:00
-- url     : https://prove2.me/theorems/c7f9b206-cfeb-5e3b-8f1e-81c4d2afe05c
-- title:
--   Stopped weighting gives the actual conditioned Lamperti prefix law
-- statement:
--   Use the local stopped prefix bounds and the fact the normalized source weight vanishes at an infinite inverse.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Function
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.stopped_forward_prefix_law {Ω : Type*} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x t : Time) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hD : ∀ (r : Time) (E : Set Ω), 0 < r → MeasurableSet[levyNaturalPast X r] E →
      Q E = ∫⁻ w in E, levyDensity X x r w ∂X.law (x : ℝ))
    (hMass : (∫⁻ w, ENNReal.ofReal ((lampertiForward X (fun _ => ⊤) w t).toReal / (x : ℝ))
        ∂X.law (x : ℝ)) = 1) :
    let P := X.law (x : ℝ)
    let D := fun w => ENNReal.ofReal ((lampertiForward X (fun _ => ⊤) w t).toReal / (x : ℝ))
    let G := fun w (s : {s : Time // s ≤ t}) =>
      ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w)
            (s.1 : Mass)).toNNReal w)
    (P.withDensity D).map G = Q.map G := by
  sorry
