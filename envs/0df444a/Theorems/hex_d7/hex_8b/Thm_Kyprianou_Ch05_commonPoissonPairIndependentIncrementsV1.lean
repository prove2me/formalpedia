-- Prove2me | Theorems.hex_d7.hex_8b.Thm_Kyprianou_Ch05_commonPoissonPairIndependentIncrementsV1
-- name    : Kyprianou.Ch05.commonPoissonPairIndependentIncrementsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:39:17.503807+00:00
-- url     : https://prove2.me/theorems/d78b0f3e-1014-4149-96dc-b10f6f3b7f1c
-- title:
--   Joint independent increments of two weighted Poisson integrals
-- statement:
--   Two weighted coordinates of a common Poisson measure have independent vector increments.
-- source:
--   Kyprianou (2006), Exercise 5.4

import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.commonPoissonPairIndependentIncrementsV1
    {E Lambda : Type} [MeasurableSpace E] [Nonempty E] [MeasurableSpace Lambda]
    (q r : E → ℝ) (hq : Measurable q) (hr : Measurable r)
    (Q : Measure Lambda) [IsProbabilityMeasure Q] (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hiq : Integrable (fun z : E => min (1 : ℝ) |q z|) Pi)
    (hir : Integrable (fun z : E => min (1 : ℝ) |r z|) Pi)
    (d e : ℝ) :
    let X := fun (t : NNReal) (w : Lambda) =>
      d * (t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y : E | 0 < q y},
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    let Y := fun (t : NNReal) (w : Lambda) =>
      e * (t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y : E | 0 < r y},
        ENNReal.ofReal (r z.2) ∂(poissonRandomMeasure K Z w)).toReal
    ∀ (n : ℕ) (t : Fin (n+1) → NNReal), Monotone t →
      iIndepFun (fun i : Fin n => fun w =>
        (X (t i.succ) w - X (t i.castSucc) w,
         Y (t i.succ) w - Y (t i.castSucc) w)) Q := by sorry
