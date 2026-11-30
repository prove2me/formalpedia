-- Prove2me | Theorems.hex_64.hex_0a.Thm_Kyprianou_Ch06_jointExponentialTailMarginalsV1
-- name    : Kyprianou.Ch06.jointExponentialTailMarginalsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:23:12.793094+00:00
-- url     : https://prove2.me/theorems/640a32dd-f767-521a-84a3-8b2d67ad1854
-- title:
--   Joint exponential survival determines both marginal tails and factorisation
-- statement:
--   The exponential joint upper-tail formula for two almost surely measurable extended nonnegative clocks determines each marginal tail and implies joint survival factorisation at all extended thresholds.
-- source:
--   Supporting lemma for Kyprianou (2006), Lemma 6.18, pp. 160–161.

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A joint exponential upper-tail formula determines both marginal tails and their factorisation. -/
theorem Kyprianou.Ch06.jointExponentialTailMarginalsV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (f g : Omega → WithTop NNReal)
    (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (a b : Real)
    (h : ∀ s t : NNReal,
      P {w | (s : WithTop NNReal) < f w ∧ (t : WithTop NNReal) < g w} =
        ENNReal.ofReal (Real.exp (-(a * (s : Real)))) *
        ENNReal.ofReal (Real.exp (-(b * (t : Real))))) :
    (∀ s : NNReal, P {w | (s : WithTop NNReal) < f w} =
      ENNReal.ofReal (Real.exp (-(a * (s : Real))))) ∧
    (∀ t : NNReal, P {w | (t : WithTop NNReal) < g w} =
      ENNReal.ofReal (Real.exp (-(b * (t : Real))))) ∧
    (∀ s t : WithTop NNReal,
      P {w | s < f w ∧ t < g w} =
        P {w | s < f w} * P {w | t < g w}) := by sorry
