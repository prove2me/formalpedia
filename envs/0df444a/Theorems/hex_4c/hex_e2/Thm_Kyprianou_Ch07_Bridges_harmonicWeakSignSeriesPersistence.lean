-- Prove2me | Theorems.hex_4c.hex_e2.Thm_Kyprianou_Ch07_Bridges_harmonicWeakSignSeriesPersistence
-- name    : Kyprianou.Ch07.Bridges.harmonicWeakSignSeriesPersistence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:40:48.996048+00:00
-- url     : https://prove2.me/theorems/4ce25104-189f-5e5d-8959-5bb259dea92d
-- title:
--   Weak-sign harmonic series and eternal strict negative persistence
-- statement:
--   Rewrite the harmonic series as a nonnegative real coefficient series. The geometric-clock sandwich and discounted exponential estimate give a positive lower bound for every finite persistence probability by sending q to one; continuity of probability for decreasing finite-prefix events gives positive eternal strict negative persistence. Conversely positive eternal persistence bounds the negative exponential uniformly from below, so the undiscounted harmonic series is bounded by minus the logarithm of the persistence probability.
-- source:
--   Kyprianou (2006), Theorem 7.1; discrete signed factor at infinite horizon.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.harmonicWeakSignSeriesPersistence {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (hZero : ∀ᵐ w ∂P, S 0 w=0)
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w∈A i} =
        ∏ i : Fin k, P {w | S 1 w∈A i}) :
    let F := ∑' n : Nat, ENNReal.ofReal (1/(n+1:Real))*P {w | 0≤S (n+1) w}
    let c := P {w | ∀ j : Nat, 0<j → S j w<0}
    (F<⊤ ↔ 0<c) ∧ (0<c → F ≤ ENNReal.ofReal (-Real.log c.toReal)) := by
  sorry
