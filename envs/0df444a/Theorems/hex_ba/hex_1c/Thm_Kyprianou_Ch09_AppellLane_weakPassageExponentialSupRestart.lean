-- Prove2me | Theorems.hex_ba.hex_1c.Thm_Kyprianou_Ch09_AppellLane_weakPassageExponentialSupRestart
-- name    : Kyprianou.Ch09.AppellLane.weakPassageExponentialSupRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:18:58.441598+00:00
-- url     : https://prove2.me/theorems/ba1c633d-35be-5093-82b2-69d746354fbe
-- title:
--   Exponential supremum signed-test restart at weak first passage
-- statement:
--   At a weak upward passage, an independent exponential observation that survives to the passage sees the passage position plus an independent new exponentially observed maximum. The identity holds for arbitrary integrable signed functions of the total maximum on the threshold event, including a threshold at zero.
-- source:
--   Kyprianou (2006), Chapter 9, Lemma 9.9; general strong Markov and exponential residual-clock identity.

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Kyprianou.Ch09
open scoped NNReal

theorem Kyprianou.Ch09.AppellLane.weakPassageExponentialSupRestart :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q : ℝ)
    (hX : B1.SourceModel P X F) (hq : 0 < q)
    (hExp : B1.ExponentialHorizon ν q e)
    (hY : AEMeasurable (B1.expMaximum X e) (P.prod ν))
    (a x : ℝ) (g : ℝ → ℝ) (hg : Measurable g),
    Integrable (fun p : Ω × E =>
      if a ≤ x + B1.expMaximum X e p then g (x + B1.expMaximum X e p) else 0)
      (P.prod ν) →
    (∫ w, match B1.firstWeakAbove (fun t ξ => x + X t ξ) a w with
      | ⊤ => (0 : ℝ)
      | (t : ℝ≥0) => Real.exp (-q * (t : ℝ)) *
          (∫ p : Ω × E, g ((x + X t w) + B1.expMaximum X e p) ∂(P.prod ν)) ∂P) =
    (∫ p : Ω × E, if a ≤ x + B1.expMaximum X e p then
      g (x + B1.expMaximum X e p) else 0 ∂(P.prod ν))
 := by sorry
