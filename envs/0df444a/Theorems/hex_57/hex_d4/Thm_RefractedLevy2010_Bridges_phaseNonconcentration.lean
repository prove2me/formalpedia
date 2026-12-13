-- Prove2me | Theorems.hex_57.hex_d4.Thm_RefractedLevy2010_Bridges_phaseNonconcentration
-- name    : RefractedLevy2010.Bridges.phaseNonconcentration
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:17:03.226931+00:00
-- url     : https://prove2.me/theorems/57d43570-1c9b-53de-a939-485c81d5c8d8
-- title:
--   A diverging continuous characteristic phase prevents bounded concentration
-- statement:
--   If the scaled law concentrates on a bounded interval, its characteristic real part is uniformly positive at small frequencies. Continuity and phase divergence force a frequency with phase pi, contradicting positivity.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.phaseNonconcentration {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → ℝ) (hY : ∀ t, Measurable (Y t))
    (phase : ℝ → ℝ → ℝ) (amp : ℝ → ℝ → ℝ)
    (hp0 : ∀ t, phase t 0 = 0)
    (hpc : ∀ t, Continuous (phase t))
    (hpdiv : ∀ ξ > 0, Tendsto (fun t => phase t ξ) (𝓝[>] 0) atTop)
    (hChar : ∀ t ξ, 0 < t →
      (∫ ω, Real.cos (ξ * Y t ω) ∂P) = Real.exp (amp t ξ) * Real.cos (phase t ξ)) :
    ∀ C : ℝ, ¬ Tendsto (fun t => P {ω | |Y t ω| ≤ C}) (𝓝[>] 0) (𝓝 1)  := by sorry
