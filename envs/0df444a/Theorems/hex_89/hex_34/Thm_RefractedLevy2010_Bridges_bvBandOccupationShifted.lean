-- Prove2me | Theorems.hex_89.hex_34.Thm_RefractedLevy2010_Bridges_bvBandOccupationShifted
-- name    : RefractedLevy2010.Bridges.bvBandOccupationShifted
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:56:35.332185+00:00
-- url     : https://prove2.me/theorems/8934b83b-75bc-5f97-957d-a34656e7c632
-- title:
--   Above-threshold stopped occupation equals the drift-shifted classical band
-- statement:
--   Before the lower threshold the bounded-variation reserve follows the shifted driver; translate its classical killed band density.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 600000

theorem RefractedLevy2010.Bridges.bvBandOccupationShifted {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q)
    (hba : b < a) (hbx : b ≤ x) (hxa : x ≤ a)
    (V : ℝ → ℝ) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (B : Set ℝ) (hB : MeasurableSet B) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    occupation P U q (fun ω => min (lower U b ω) (upper U a ω)) B =
      ∫⁻ y in B, ENNReal.ofReal (baseDensity V (a-b) (x-b) (y-b))  := by sorry
