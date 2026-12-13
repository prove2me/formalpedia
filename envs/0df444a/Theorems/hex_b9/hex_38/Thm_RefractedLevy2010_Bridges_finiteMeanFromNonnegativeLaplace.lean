-- Prove2me | Theorems.hex_b9.hex_38.Thm_RefractedLevy2010_Bridges_finiteMeanFromNonnegativeLaplace
-- name    : RefractedLevy2010.Bridges.finiteMeanFromNonnegativeLaplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:09:51.444636+00:00
-- url     : https://prove2.me/theorems/b938b49e-958e-5f5e-80b1-38b8b3cf3c78
-- title:
--   Nonnegative Laplace increments imply a finite mean
-- statement:
--   Positive difference quotients are bounded by a positive exponential moment. Fatou then makes the negative part integrable.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.finiteMeanFromNonnegativeLaplace {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y)
    (hI : ∀ s > (0:ℝ), Integrable (fun ω => Real.exp (s*Y ω)) P)
    (hM : ∀ s > (0:ℝ), 1 ≤ ∫ ω,Real.exp (s*Y ω) ∂P) :
    Integrable Y P  := by sorry
