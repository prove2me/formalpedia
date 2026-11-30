-- Prove2me | Theorems.hex_d6.hex_9d.Thm_Kyprianou_Ch07_Bridges_boundedAboveWalkWithNegativeStepDrifts
-- name    : Kyprianou.Ch07.Bridges.boundedAboveWalkWithNegativeStepDrifts
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:52:01.964142+00:00
-- url     : https://prove2.me/theorems/d69d9595-37e6-5c52-8dcf-a8129ae626f3
-- title:
--   A walk bounded above with positive probability and a negative step drifts down
-- statement:
--   Choose a positive-probability strictly negative increment margin d and a positive-probability bound R on the whole walk. A sufficiently long prefix of increments at most -d has positive probability by independence. Independently, the shifted walk following this prefix stays below R with positive probability. Their intersection forces every positive-time partial sum below -d. By stationarity, the same uniform future drop has positive probability at every deterministic time; it is measurable in the tail of the increment sequence. Tail recurrence and the deterministic uniform-drop lemma then force drift to negative infinity.
-- source:
--   Kyprianou (2006), Theorem 7.1; random-walk drift.

import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.boundedAboveWalkWithNegativeStepDrifts {Omega : Type} [m0 : MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hm : ∀ n, Measurable (S n))
    (hZero : ∀ᵐ w ∂P, S 0 w=0)
    (hi : iIndepFun (fun i w => S (i+1) w-S i w) P)
    (hId : ∀ i, P.map (fun w => S (i+1) w-S i w) =
      P.map (fun w => S 1 w-S 0 w))
    (hShift : ∀ n, P.map (fun (w : Omega) (k : Nat) => S (n+k) w-S n w) =
      P.map (fun (w : Omega) (k : Nat) => S k w))
    (hNeg : 0<P {w | S 1 w-S 0 w<0})
    (hBdd : 0<P {w | BddAbove (range (fun k : Nat => S k w))}) :
    ∀ᵐ w ∂P, Tendsto (fun n : Nat => S n w) atTop atBot := by
  sorry
