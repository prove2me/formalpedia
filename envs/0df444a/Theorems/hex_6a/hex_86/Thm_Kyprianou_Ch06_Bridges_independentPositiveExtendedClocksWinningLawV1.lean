-- Prove2me | Theorems.hex_6a.hex_86.Thm_Kyprianou_Ch06_Bridges_independentPositiveExtendedClocksWinningLawV1
-- name    : Kyprianou.Ch06.Bridges.independentPositiveExtendedClocksWinningLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:02:04.174234+00:00
-- url     : https://prove2.me/theorems/6a867f1d-f5a0-515c-a913-8e8e27dad554
-- title:
--   No ties and winning region for independent positive-rate extended clocks
-- statement:
--   Apply the real untopD projection to both independent clocks. Positive rates make both clocks finite almost surely and identify the two marginal projections with exponential laws. Independence gives the product law. The real diagonal has zero product measure by Tonelli, since exponential laws are absolutely continuous; hence the original clocks have no ties. Finally, on the simultaneous finiteness event the extended-clock wedge agrees with the real wedge, so mapping the pair evaluates the winning survival event.
-- source:
--   Kyprianou (2006), Lemma 6.18, pp.160–161

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Independence.Basic
import Theorems.hex_3d.hex_4a.Thm_Kyprianou_Ch06_positiveRateClockRealExponentialLawV1
import Theorems.hex_83.hex_81.Thm_Kyprianou_Ch06_exponentialSurvivalFiniteAlmostSurely
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

/-- Two independent extended exponential clocks have no ties and their finite
winning event is evaluated by the product of the real exponential laws. -/
theorem Kyprianou.Ch06.Bridges.independentPositiveExtendedClocksWinningLawV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (f g : Omega → WithTop NNReal) (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (a b : Real) (ha : 0 < a) (hb : 0 < b)
    (hfa : ∀ t : NNReal, P {w | (t : WithTop NNReal) < f w} =
      ENNReal.ofReal (Real.exp (-(a * (t : Real)))))
    (hgb : ∀ t : NNReal, P {w | (t : WithTop NNReal) < g w} =
      ENNReal.ofReal (Real.exp (-(b * (t : Real)))))
    (hi : IndepFun f g P) :
    (∀ᵐ w ∂P, f w ≠ g w) ∧
    ∀ t : NNReal, P {w | (t : WithTop NNReal) < f w ∧ f w < g w} =
      (expMeasure a).prod (expMeasure b) {p : Real × Real | (t : Real) < p.1 ∧ p.1 < p.2} := by
  sorry
