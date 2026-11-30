-- Prove2me | Theorems.hex_94.hex_27.Thm_Kyprianou_Ch05_independentRandomClockSurvivalGenericV1
-- name    : Kyprianou.Ch05.independentRandomClockSurvivalGenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:34:02.442936+00:00
-- url     : https://prove2.me/theorems/94272990-8c85-4e7b-8e50-dbe297b52683
-- title:
--   Independent killing at a measurable random clock, generic state space
-- statement:
--   A measurable event and clock determined by a random state independent of an exponential killing time have survival probability given by the exponentially discounted event integral under the state law.
-- source:
--   Kyprianou (2006), Ch. 5, passage before independent killing.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.independentRandomClockSurvivalGenericV1
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → E) (hW : AEMeasurable W P) (death : Ω → WithTop NNReal)
    (hd : Measurable death) (hi : IndepFun death W P) (η : ℝ)
    (hSurv : ∀ t : NNReal, P {w : Ω | (t : WithTop NNReal) < death w} =
      ENNReal.ofReal (Real.exp (-η*(t : ℝ))))
    (T : E → ENNReal) (hT : Measurable T) (C : Set E) (hC : MeasurableSet C) :
    P {w | W w ∈ C ∧ T (W w) < (death w : ENNReal)} =
      ∫⁻ f, if f ∈ C ∧ T f ≠ ⊤ then
        ENNReal.ofReal (Real.exp (-η * (T f).toReal)) else 0 ∂(P.map W) := by sorry
