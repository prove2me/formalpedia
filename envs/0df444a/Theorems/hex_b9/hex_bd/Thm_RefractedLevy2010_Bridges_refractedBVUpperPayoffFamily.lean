-- Prove2me | Theorems.hex_b9.hex_bd.Thm_RefractedLevy2010_Bridges_refractedBVUpperPayoffFamily
-- name    : RefractedLevy2010.Bridges.refractedBVUpperPayoffFamily
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:45:19.859954+00:00
-- url     : https://prove2.me/theorems/b9bd99c2-b403-55f8-a388-3962a30d11cd
-- title:
--   Canonical upper-exit payoff as a function of the initial reserve
-- statement:
--   Apply the exact bounded path-payoff restart to the measurable strict two-sided upper-exit functional.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.refractedBVUpperPayoffFamily {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q a : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q) :
    ∃ p : ℝ → ℝ, Measurable p ∧
      (∀ x (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
        p x = exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω}) ∧
      ∀ x (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
      ∀ (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T) (A : Set Ω),
        MeasurableSet[hT.measurableSpace] A → (∀ ω ∈ A, T ω < ∞) →
        (∫ ω in A, Real.exp (-q*(T ω).toReal) *
          (if upper (fun s => U ((T ω).toNNReal+s)) a ω <
            lower (fun s => U ((T ω).toNNReal+s)) 0 ω then
            Real.exp (-q*(upper (fun s => U ((T ω).toNNReal+s)) a ω).toReal) else 0) ∂P) =
        ∫ ω in A, Real.exp (-q*(T ω).toReal) * p (U (T ω).toNNReal ω) ∂P  := by sorry
