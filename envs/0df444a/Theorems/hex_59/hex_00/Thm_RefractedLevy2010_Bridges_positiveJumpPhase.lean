-- Prove2me | Theorems.hex_59.hex_00.Thm_RefractedLevy2010_Bridges_positiveJumpPhase
-- name    : RefractedLevy2010.Bridges.positiveJumpPhase
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:19:39.981694+00:00
-- url     : https://prove2.me/theorems/59007301-045a-5141-94a4-4cd907991945
-- title:
--   Infinite small-jump first moment forces divergence of the compensated phase
-- statement:
--   The scaled imaginary small-jump integrand is nonnegative and converges pointwise to the jump magnitude times the frequency. Fatou gives divergence when the first moment is infinite.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.positiveJumpPhase (ν : Measure ℝ) (a : ℝ) (ha : 0 < a)
    (hinf : (∫⁻ y, ENNReal.ofReal |y| ∂ν) = ⊤)
    (hInt : ∀ t > 0, Integrable (fun y : ℝ => a*|y| - t*Real.sin (a*|y|/t)) ν) :
    Tendsto (fun t : ℝ => ∫ y, a*|y| - t*Real.sin (a*|y|/t) ∂ν)
      (𝓝[>] 0) atTop  := by sorry
