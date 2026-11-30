-- Prove2me | Theorems.hex_70.hex_c3.Thm_Kyprianou_Ch07_Bridges_renewalCrossingProbabilitySum
-- name    : Kyprianou.Ch07.Bridges.renewalCrossingProbabilitySum
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:13:57.551122+00:00
-- url     : https://prove2.me/theorems/70c3e7d1-5d10-5bcb-a404-99df1c5a6a25
-- title:
--   Sum of independent next-mark crossing probabilities as a renewal integral
-- statement:
--   Use the joint law of the current renewal epoch and fresh mark. Integrating the measurable crossing set over the epoch coordinate gives its renewal interval probability. Tonelli exchanges the sum over epochs and the mark integral.
-- source:
--   Erickson (1973), Lemmas 1–3.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.renewalCrossingProbabilitySum {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (S Z : Nat → Omega → Real) (F : Measure Real) [IsProbabilityMeasure F]
    (mu : Nat → Measure Real) [∀ n, IsProbabilityMeasure (mu n)]
    (hS : ∀ n, Measurable (S n)) (hZ : ∀ n, Measurable (Z n))
    (hPair : ∀ n, P.map (fun w => (S n w,Z n w)) = (mu n).prod F)
    (c : Real) (hc : 0<c) :
    (∑' n, P {w | 0<Z n w ∧ 0≤S n w ∧ S n w≤Z n w/c}) =
      ∫⁻ x in Ioi (0:Real), (Measure.sum mu) (Icc 0 (x/c)) ∂F := by
  sorry
