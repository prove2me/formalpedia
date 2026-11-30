-- Prove2me | Theorems.hex_c6.hex_24.Thm_Kyprianou_Ch06_WorkerC_restrictedPathLawLimitUnderContactApproximation
-- name    : Kyprianou.Ch06.WorkerC.restrictedPathLawLimitUnderContactApproximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:27:07.950803+00:00
-- url     : https://prove2.me/theorems/c624510f-57d5-59f7-a42b-d1cd4bfc39f9
-- title:
--   Restricted path law factorisation survives contact approximation
-- statement:
--   Suppose measurable coordinate paths have restricted laws which factor into event probabilities times a common law. If event membership eventually agrees almost surely with a limiting event and the coordinates converge almost surely on that event, the limiting restricted path law has the same factorisation.
-- source:
--   Auxiliary result for local time regeneration in Kyprianou (2006), Chapter 6

import Theorems.hex_44.hex_8c.Thm_Kyprianou_Ch06_WorkerC_restrictedLawLimitUnderContactApproximation
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

/-- Varying-event factorisations of full coordinate path laws survive
almost sure coordinatewise convergence on the limiting event. -/

theorem Kyprianou.Ch06.WorkerC.restrictedPathLawLimitUnderContactApproximation {Omega I E : Type} [MeasurableSpace Omega]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : Nat → Omega → I → E) (V Z : Omega → I → E)
    (hY : ∀ n i, Measurable (fun w => Y n w i))
    (hV : ∀ i, Measurable (fun w => V w i)) (hZ : ∀ i, Measurable (fun w => Z w i))
    (D : Nat → Set Omega) (A : Set Omega)
    (hD : ∀ n, MeasurableSet (D n)) (hA : MeasurableSet A)
    (hEvents : ∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∈ D n ↔ w ∈ A)
    (hLimit : ∀ᵐ w ∂P, w ∈ A → ∀ i, Tendsto (fun n => Y n w i) atTop (nhds (V w i)))
    (hLaw : ∀ n, (P.restrict (D n)).map (Y n) = P (D n) • P.map Z) :
    (P.restrict A).map V = P A • P.map Z := by
  sorry
