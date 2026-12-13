-- Prove2me | Theorems.hex_a7.hex_b1.Thm_RefractedLevy2010_Bridges_bvBandOccupationAboveRaw
-- name    : RefractedLevy2010.Bridges.bvBandOccupationAboveRaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:06:05.058859+00:00
-- url     : https://prove2.me/theorems/a7b1575f-c4e0-594b-8921-2a8e82ae2099
-- title:
--   Band occupation from above the threshold splits into the shifted band and a lower restart
-- statement:
--   The extended restart identity gives the shifted classical band plus the expected occupation at the reserve after the discounted lower crossing.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.bvBandOccupationAboveRaw {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 < q)
    (hb : 0 ≤ b) (hba : b < a) (hbx : b ≤ x) (hxa : x ≤ a)
    (V : ℝ → ℝ) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (B : Set ℝ) (hB : MeasurableSet B) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (p : ℝ → ℝ)
    (hp : occupation P U q (fun ω => min (lower U 0 ω) (upper U a ω)) B = ENNReal.ofReal (p x))
    (hRestart : ∀ (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T) (A : Set Ω),
        MeasurableSet[hT.measurableSpace] A →
        (∀ ω, T ω < min (lower U 0 ω) (upper U a ω) → ω ∈ A) →
        (∀ ω ∈ A, T ω ≤ min (lower U 0 ω) (upper U a ω) ∧ T ω < ⊤) →
        let K := fun ω => min (lower U 0 ω) (upper U a ω)
        occupation P U q K B = occupation P U q (fun ω => min (T ω) (K ω)) B +
          ENNReal.ofReal (∫ ω in A, Real.exp (-q*(T ω).toReal)*p (U (T ω).toNNReal ω) ∂P)) :
    ENNReal.ofReal (p x) =
      (∫⁻ y in B, ENNReal.ofReal (baseDensity V (a-b) (x-b) (y-b))) +
        ENNReal.ofReal (∫ ω in {ω | lower U b ω < upper U a ω},
          Real.exp (-q*(lower U b ω).toReal)*p (U (lower U b ω).toNNReal ω) ∂P)  := by sorry
