-- Prove2me | Theorems.hex_71.hex_9a.Thm_Kyprianou_Ch05_WorkerF_normalizedPushforwardIntegral
-- name    : Kyprianou.Ch05.WorkerF.normalizedPushforwardIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:37:13.78746+00:00
-- url     : https://prove2.me/theorems/719ab65f-e075-4409-a61f-ddeade17daf5
-- title:
--   normalizedPushforwardIntegral
-- statement:
--   Evaluate the normalized pushforward Laplace integral by the integral map and scalar measure identities.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.normalizedPushforwardIntegral
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Set Ω) (f : Ω → ℝ) (b : ℝ)
    (hf : AEMeasurable f (P.restrict E)) :
    (∫ z, Real.exp (-b*z) ∂((P E)⁻¹ • Measure.map f (P.restrict E))) =
      (∫ w in E, Real.exp (-b*f w) ∂P) / (P E).toReal := by
  sorry
