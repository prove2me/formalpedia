-- Prove2me | Theorems.hex_bc.hex_df.Thm_RefractedLevy2010_Bridges_bvBandBelowScalar
-- name    : RefractedLevy2010.Bridges.bvBandBelowScalar
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:06:00.048178+00:00
-- url     : https://prove2.me/theorems/bcdfe6e2-f719-55ef-bbe9-a9d56d30b934
-- title:
--   Real below-threshold band occupation recurrence
-- statement:
--   Split at the refraction level, and extend the recurrence to negative states where ruin is immediate and the scale vanishes.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 550000

theorem RefractedLevy2010.Bridges.bvBandBelowScalar {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ b q a : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 < q)
    (hb : 0 < b) (hba : b < a) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (B : Set ℝ) (hB : MeasurableSet B) (p : ℝ → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp : ∀ x (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
      occupation P U q (fun ω => min (lower U 0 ω) (upper U a ω)) B = ENNReal.ofReal (p x))
    (hRestart : ∀ x (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
      ∀ (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T) (A : Set Ω),
        MeasurableSet[hT.measurableSpace] A →
        (∀ ω, T ω < min (lower U 0 ω) (upper U a ω) → ω ∈ A) →
        (∀ ω ∈ A, T ω ≤ min (lower U 0 ω) (upper U a ω) ∧ T ω < ⊤) →
        let K := fun ω => min (lower U 0 ω) (upper U a ω)
        occupation P U q K B = occupation P U q (fun ω => min (T ω) (K ω)) B +
          ENNReal.ofReal (∫ ω in A, Real.exp (-q*(T ω).toReal)*p (U (T ω).toNNReal ω) ∂P)) :
    let D := B ∩ Icc 0 b
    let R := ((∫ y in D,W (b-y))+p b)/W b
    ∀ x ≤ b, p x = W x*R-∫ y in D,W (x-y)  := by sorry
