-- Prove2me | Theorems.hex_8c.hex_6a.Thm_RefractedLevy2010_Bridges_thresholdIntegralLimit
-- name    : RefractedLevy2010.Bridges.thresholdIntegralLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T09:58:43.288989+00:00
-- url     : https://prove2.me/theorems/8c6a2c49-9a2d-53bd-b79a-21940411e76f
-- title:
--   Convergence of refracted occupation integrals off the threshold
-- statement:
--   For measurable approximations converging almost everywhere to a limit which has zero time at the threshold, their strict-threshold indicator integrals converge.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Topology

theorem RefractedLevy2010.Bridges.thresholdIntegralLimit (u : ℕ → ℝ → ℝ) (v : ℝ → ℝ) (b T : ℝ)
    (hu : ∀ n, Measurable (u n))
    (hlim : ∀ᵐ s ∂(volume.restrict (uIoc (0 : ℝ) T)),
      Tendsto (fun n => u n s) atTop (𝓝 (v s)))
    (hne : ∀ᵐ s ∂(volume.restrict (uIoc (0 : ℝ) T)), v s ≠ b) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..T, if b < u n s then (1 : ℝ) else 0)
      atTop (𝓝 (∫ s in (0 : ℝ)..T, if b < v s then (1 : ℝ) else 0))  := by sorry
