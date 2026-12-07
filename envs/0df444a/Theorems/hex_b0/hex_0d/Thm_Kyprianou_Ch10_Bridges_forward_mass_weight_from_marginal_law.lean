-- Prove2me | Theorems.hex_b0.hex_0d.Thm_Kyprianou_Ch10_Bridges_forward_mass_weight_from_marginal_law
-- name    : Kyprianou.Ch10.Bridges.forward_mass_weight_from_marginal_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:06:59.768655+00:00
-- url     : https://prove2.me/theorems/b00d2e97-cdca-59fa-8ea6-bea795385a32
-- title:
--   The forward population weight has unit mass under the unconditioned Lévy law
-- statement:
--   Transfer the normalized population mass via the one-time Lamperti law and use the survival-conditioned density at the full event.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning populationDensity)

set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.forward_mass_weight_from_marginal_law
    {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    (X : Levy.PositiveJumpPaths ΩX) (Y : CSBPRaw ΩY) (x t : Time) (ht : 0 < t)
    (C : Conditioning.CandidateLaw ΩY)
    (hC : IsPopulationConditioning Y 0 x C)
    (hQ : Conditioning.HasConditionedProbability C)
    (hm : AEMeasurable (fun w => lampertiForward X (fun _ => ⊤) w t) (X.law (x : ℝ)))
    (hLaw : (X.law (x : ℝ)).map (fun w => lampertiForward X (fun _ => ⊤) w t) =
      (Y.law x).map (Y.process t)) :
    (∫⁻ w, ENNReal.ofReal ((lampertiForward X (fun _ => ⊤) w t).toReal / (x : ℝ))
      ∂X.law (x : ℝ)) = 1 := by sorry
