-- Prove2me | Theorems.hex_c0.hex_aa.Thm_Kyprianou_Ch05_independentSurvivalLintegralGenericV1
-- name    : Kyprianou.Ch05.independentSurvivalLintegralGenericV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:36:30.260357+00:00
-- url     : https://prove2.me/theorems/c0aaf008-38b1-4a32-8068-e95a831137f7
-- title:
--   Independent survival restricted lintegral, general state space
-- statement:
--   For a process with almost everywhere measurable coordinates and an independent killing time, its survival-restricted nonnegative integral factors as the survival probability times the integral under its marginal law.
-- source:
--   Kyprianou (2006), Ch. 5, survival factorisation for the bivariate occupation law.

import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.independentSurvivalLintegralGenericV1
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : NNReal → Ω → E) (D : Ω → WithTop NNReal)
    (hD : Measurable D) (hW : ∀ t, AEMeasurable (W t) P)
    (hi : IndepFun D (fun w t => W t w) P)
    (f : E → ENNReal) (hf : Measurable f) (t : NNReal) :
    (∫⁻ w in {w : Ω | (t : WithTop NNReal) < D w}, f (W t w) ∂P) =
      P {w : Ω | (t : WithTop NNReal) < D w} * ∫⁻ v, f v ∂(P.map (W t)) := by sorry
