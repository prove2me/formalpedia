-- Prove2me | Theorems.hex_d0.hex_af.Thm_Kyprianou_Ch07_recurrentDiscreteGreenBoundaryReciprocalNotIntegrableV1
-- name    : Kyprianou.Ch07.recurrentDiscreteGreenBoundaryReciprocalNotIntegrableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:16:59.907874+00:00
-- url     : https://prove2.me/theorems/d0afbb73-651c-58f8-a405-3d8153c03ad4
-- title:
--   Kyprianou.Ch07.recurrentDiscreteGreenBoundaryReciprocalNotIntegrableV1
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.recurrentDiscreteGreenBoundaryReciprocalNotIntegrableV1 from oversized parent candidate 7900116dfd2d2370f592b5effe1068db5c0ac64a985e38a6e51b7086e3173126.
-- source:
--   candidate-decomposition:b25b477f-58c2-5cc6-8b01-eb102c1b9d2a:7900116dfd2d2370f592b5effe1068db5c0ac64a985e38a6e51b7086e3173126

import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem Kyprianou.Ch07.recurrentDiscreteGreenBoundaryReciprocalNotIntegrableV1
    (M : Measure ℝ) [IsProbabilityMeasure M] (hn : M ≠ Measure.dirac 0)
    (hf : ¬ ∃ a : ℝ, 0 < a ∧
      (∑' n : ℕ, (Measure.pi (fun _ : Fin (n+1) => M)) {z | |∑ i, z i| < a}) < ⊤)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ IntegrableOn (fun θ => ((1-charFun M θ)⁻¹).re) (Ioo (-δ) δ) volume := by sorry
