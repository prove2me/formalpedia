-- Prove2me | Theorems.hex_ac.hex_ad.Thm_RefractedLevy2010_Bridges_adaptedAvoidanceExistence
-- name    : RefractedLevy2010.Bridges.adaptedAvoidanceExistence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:25:43.783119+00:00
-- url     : https://prove2.me/theorems/acad994f-777d-51b6-b437-4a4bab485f49
-- title:
--   Strong refraction from small-time increment nonconcentration
-- statement:
--   Adapted smooth Picard solutions have an ordered limit with bounded-slope correction. Nonconcentration excludes threshold occupation for that limit, identifying the original strict refraction equation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.adaptedAvoidanceExistence {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b x : ℝ) (hδ : 0 ≤ δ)
    (hBad : ¬ Tendsto (fun h : ℝ => P {ω | |X.X h.toNNReal ω| ≤ δ*h})
      (𝓝[>] 0) (𝓝 1)) :
    ∃ U : ℝ≥0 → Ω → ℝ, IsSolution X δ b x U  := by sorry
