-- Prove2me | Theorems.hex_9a.hex_d4.Thm_Kyprianou_Ch10_Grey_zero_start_population_cluster
-- name    : Kyprianou.Ch10.Grey.zero_start_population_cluster
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:21:00.746145+00:00
-- url     : https://prove2.me/theorems/9ad41878-949e-5589-829e-79edf840e407
-- title:
--   A joint zero-start law realizes the limiting coordinate Laplace transforms
-- statement:
--   Take one joint cluster as the positive starts decrease to zero; continuity at zero ensures no mass at infinity at fixed times.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.zero_start_population_cluster {ι : Type} (P : Time → ProbabilityMeasure (ι → Mass))
    (u : ι → Time → Time) (J : ι → Time → Mass) (hJ : ∀ t θ, J t θ ≤ 1)
    (hJ0 : ∀ t, J t 0 = 1) (hCont : ∀ t, ContinuousAt (J t) 0)
    (hL : ∀ (x : Time), 0 < x → ∀ t θ,
      (∫⁻ p, expNegMass θ (p t) ∂(P x : Measure (ι → Mass))) =
        expNegMass (u t θ) (x : Mass) * J t θ) :
    ∃ ν : ProbabilityMeasure (ι → Mass), ∀ t θ,
      (∫⁻ p, expNegMass θ (p t) ∂(ν : Measure (ι → Mass))) = J t θ := by sorry
