-- Prove2me | Theorems.hex_86.hex_dd.Thm_Kyprianou_Ch09_AppellLane_outerLawOfMonotoneObservation
-- name    : Kyprianou.Ch09.AppellLane.outerLawOfMonotoneObservation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:29:24.242189+00:00
-- url     : https://prove2.me/theorems/86dd418e-0e1d-593c-ab5a-4d756d16fdbb
-- title:
--   Outer exponential law transfers to measurable monotone observations
-- statement:
--   Two exponential clocks with the same positive-rate outer survival law give the same law for any almost surely measurable time-monotone observation of an independent sample. The clocks themselves need not be measurable.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology

/-- Exact strict survival probabilities already force the mass at infinity
to vanish, without requiring the clock itself to be measurable. -/

theorem Kyprianou.Ch09.AppellLane.outerLawOfMonotoneObservation {Ω E E' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace E']
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (ν' : Measure E') [IsProbabilityMeasure ν']
    (q : ℝ) (hq : 0 < q) (e : E → WithTop ℝ≥0) (e' : E' → WithTop ℝ≥0)
    (hexp : ∀ t : ℝ≥0, ν {u | (t : WithTop ℝ≥0) < e u} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))))
    (hexp' : ∀ t : ℝ≥0, ν' {u | (t : WithTop ℝ≥0) < e' u} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))))
    (G : Ω → WithTop ℝ≥0 → ℝ)
    (hmono : ∀ᵐ w ∂P, Monotone (fun t : ℝ≥0 => G w t))
    (hY : AEMeasurable (fun p : Ω × E => G p.1 (e p.2)) (P.prod ν))
    (hY' : AEMeasurable (fun p : Ω × E' => G p.1 (e' p.2)) (P.prod ν')) :
    (P.prod ν).map (fun p : Ω × E => G p.1 (e p.2)) =
    (P.prod ν').map (fun p : Ω × E' => G p.1 (e' p.2)) := by sorry
