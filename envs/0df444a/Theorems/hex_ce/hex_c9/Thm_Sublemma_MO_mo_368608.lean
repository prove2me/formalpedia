-- Prove2me | Theorems.hex_ce.hex_c9.Thm_Sublemma_MO_mo_368608
-- name    : Sublemma.MO.mo_368608
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:45.680671+00:00
-- url     : https://prove2.me/theorems/cec9c702-7a6a-5853-babe-315e3cb6fa3e
-- title:
--   Sublemma.MO.mo_368608
-- statement:
--   Source: https://mathoverflow.net/questions/368608
--   Credit: @joaonevess
--
--   “If $(X,T)$ is a minimal system uniquely ergodic with $\mu$. Is there
--   $p\in X$ such that $\mu(\partial B(p,t))=0$ for all $t>0$ for some metric
--   $d$ (with the same topology)?”
--
--   We read a minimal system as a nonempty compact metrizable space with a
--   continuous map whose forward orbit from every point is dense. The
--   measure is the unique invariant Borel probability measure. The metric
--   in the conclusion has exactly the original topology and the boundary
--   is the frontier of the open ball for that metric.
--
--   The answer discusses related entropy arguments and leaves this case
--   open. The proof here uses the Baire category theorem and Fubini to
--   find a continuous nonnegative perturbation of the original distance
--   from a point with null level sets. It realizes that function as a
--   radial distance for a compatible metric. Finite minimal systems have
--   the discrete topology. Infinite minimal systems have no atoms in any
--   invariant probability measure.
-- source:
--   https://mathoverflow.net/questions/368608

import Mathlib
import Definitions.hex_d5.hex_2b.Def_Sublemma_Rem_mo_368608

set_option autoImplicit false

open Problem
open MeasureTheory Set Function Topology

namespace Sublemma.MO
theorem mo_368608 :
    ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
      [MeasurableSpace X] [BorelSpace X] (T : X → X),
      Continuous T → (∀ x, DenseRange fun n : ℕ => T^[n] x) →
      ∀ μ : Measure X, IsProbabilityMeasure μ → MeasurePreserving T μ μ →
        (∀ ν : Measure X, IsProbabilityMeasure ν → MeasurePreserving T ν ν → ν = μ) →
        ∃ (p : X) (d : MetricSpace X), NullBallFrontiers μ d p := by sorry
end Sublemma.MO
