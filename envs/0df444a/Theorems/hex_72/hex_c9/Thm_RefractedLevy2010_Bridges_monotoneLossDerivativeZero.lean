-- Prove2me | Theorems.hex_72.hex_c9.Thm_RefractedLevy2010_Bridges_monotoneLossDerivativeZero
-- name    : RefractedLevy2010.Bridges.monotoneLossDerivativeZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:59:33.364479+00:00
-- url     : https://prove2.me/theorems/72c94aeb-b134-5a44-9986-60f403ad1ed6
-- title:
--   Zero derivative for monotone losses with vanishing small-time Laplace deficit
-- statement:
--   Fatou and Fubini show that the derivative of the monotone loss cannot be positive on a path-time set of positive measure.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology ENNReal

theorem RefractedLevy2010.Bridges.monotoneLossDerivativeZero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : ℝ → Ω → ℝ) (hS : Measurable (Function.uncurry S))
    (hM : ∀ᵐ ω ∂P, Monotone (fun t => S t ω))
    (hL : ∀ t : ℝ, 0 < t →
      Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal
        (1 - Real.exp (-((n : ℝ)+1) * (S (t+1/((n : ℝ)+1)) ω-S t ω))) ∂P)
        atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), HasDerivAt (fun t => S t ω) 0 t  := by sorry
