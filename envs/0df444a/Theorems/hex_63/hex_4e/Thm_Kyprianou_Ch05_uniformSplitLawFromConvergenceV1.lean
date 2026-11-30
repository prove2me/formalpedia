-- Prove2me | Theorems.hex_63.hex_4e.Thm_Kyprianou_Ch05_uniformSplitLawFromConvergenceV1
-- name    : Kyprianou.Ch05.uniformSplitLawFromConvergenceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:05:13.548101+00:00
-- url     : https://prove2.me/theorems/634e6535-d5ee-5470-8355-2ebb2e55bdab
-- title:
--   Uniform split law from joint and jump limit tests
-- statement:
--   Uniform split law from joint and jump limit tests
-- source:
--   Kyprianou (2006), Exercise 5.3.

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal BoundedContinuousFunction
set_option autoImplicit false

theorem Kyprianou.Ch05.uniformSplitLawFromConvergenceV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (V W Z Uunif : Omega → Real)
    (hV : Measurable V) (hW : Measurable W)
    (hZ : Measurable Z) (hU : Measurable Uunif)
    (hUniform : Measure.map Uunif P = (volume : Measure Real).restrict (Icc (0 : Real) 1))
    (hIndependent : ∀ (A : Set Real) (B : Set (Real × Real × Real)),
      MeasurableSet A → MeasurableSet B →
      P {w | Uunif w ∈ A ∧ (V w,W w,Z w) ∈ B} =
        P {w | Uunif w ∈ A} * P {w | (V w,W w,Z w) ∈ B})
    (Pi : Measure Real) [SigmaFinite Pi] (d mu : Real)
    (hMoment : (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) < ⊤)
    (E : (Real × Real → Real) → Real → Real)
    (hLim : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (E f) atTop (nhds (d / mu * f (0,0) +
        (1 / mu) * (∫ y in Ici (0 : Real), ∫ z in Ioi y, f (z-y,y) ∂Pi ∂volume))))
    (hPair : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (E f) atTop (nhds (∫ w, f (V w,W w) ∂P)))
    (hJump : ∀ g : Real → Real, Continuous g →
      (∃ M : Real, 0 ≤ M ∧ ∀ z, |g z| ≤ M) →
      Tendsto (E (fun p => g (p.1+p.2))) atTop (nhds (∫ w, g (Z w) ∂P))) :
    Measure.map (fun w => (V w,W w)) P =
      Measure.map (fun w => ((1-Uunif w)*Z w,Uunif w*Z w)) P := by sorry
