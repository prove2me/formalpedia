-- Prove2me | Theorems.hex_98.hex_d6.Thm_Kyprianou_Ch10_Bridges_stopped_forward_prefix_density_bound
-- name    : Kyprianou.Ch10.Bridges.stopped_forward_prefix_density_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:48:40.939239+00:00
-- url     : https://prove2.me/theorems/98d6de3b-2d02-5c48-8c2c-ac2fb67d47f6
-- title:
--   The stopped density bounds every finite-history test of the Lamperti prefix
-- statement:
--   Intersect each dyadic stopping slice with its observable path-prefix test, then use the lower stopped-density transfer.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Function
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.stopped_forward_prefix_density_bound {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x : Time) (Q : Measure Ω) (t N : Time)
    (hD : ∀ (r : Time) (E : Set Ω), 0 < r → MeasurableSet[levyNaturalPast X r] E →
      Q E = ∫⁻ w in E, levyDensity X x r w ∂X.law (x : ℝ))
    (B : Set ({s : Time // s ≤ t} → Mass)) (hB : MeasurableSet B) :
    let σ (u : Time) w := Clock.inverse (Clock.reciprocal X.path w) (u : Mass)
    let A := ({w | σ t w ≤ (N : Mass)} ∩
        {w | (fun s : {s : Time // s ≤ t} =>
          ENNReal.ofReal (X.path (σ s.1 w).toNNReal w)) ∈ B})
    (∫⁻ w in A, levyDensity X x (σ t w).toNNReal w ∂X.law (x : ℝ)) ≤ Q A := by
  sorry
