-- Prove2me | Theorems.hex_55.hex_08.Thm_Kyprianou_Ch10_Grey_compact_population_laplace_cluster
-- name    : Kyprianou.Ch10.Grey.compact_population_laplace_cluster
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:38:03.28055+00:00
-- url     : https://prove2.me/theorems/550808f3-3f72-5f33-a675-3af0027fccb4
-- title:
--   Coordinate Laplace transforms pass to the joint population cluster
-- statement:
--   Apply weak convergence on single-coordinate finite marginals to the continuous bounded Laplace integrand.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prokhorov

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.compact_population_laplace_cluster {ι : Type} (P : ℕ → ProbabilityMeasure (ι → Mass)) :
    ∃ (ν : ProbabilityMeasure (ι → Mass)) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
      ∀ (t : ι) (θ : Time), 0 < θ →
        Tendsto (fun n => ∫ p, (expNegMass θ (p t)).toReal ∂(P n : Measure (ι → Mass))) (U : Filter ℕ)
          (nhds (∫ p, (expNegMass θ (p t)).toReal ∂(ν : Measure (ι → Mass)))) := by sorry
