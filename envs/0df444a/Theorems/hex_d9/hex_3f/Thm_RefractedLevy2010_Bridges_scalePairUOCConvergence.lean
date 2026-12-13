-- Prove2me | Theorems.hex_d9.hex_3f.Thm_RefractedLevy2010_Bridges_scalePairUOCConvergence
-- name    : RefractedLevy2010.Bridges.scalePairUOCConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:47:10.069655+00:00
-- url     : https://prove2.me/theorems/d93ff5ed-e44c-589a-a9d1-72d42c2a3741
-- title:
--   Both original and shifted scale functions converge locally uniformly
-- statement:
--   Recover both exponents from path convergence and match the nonnegative scale transforms. Diverging bounded-variation drifts preserve convergence at the zero endpoint.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 600000

private theorem toGenericScale {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) : IsScale X.ψ q W :=
  ⟨hW.1,hW.2.1,hW.2.2.1,hW.2.2.2.1,fun θ hθ hqθ => by
    simpa only [neg_mul] using hW.2.2.2.2 θ hθ hqθ⟩

theorem RefractedLevy2010.Bridges.scalePairUOCConvergence {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ) (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ) (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (hA : StrongApprox X Xn δ) (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction (Xn n) q (Wn n))
    (hVn : ∀ n, IsScale (fun θ => (Xn n).ψ θ-δ*θ) q (Vn n)) :
    (∀ x : ℝ, Tendsto (fun n => Wn n x) atTop (𝓝 (W x))) ∧
    (∀ x : ℝ, Tendsto (fun n => Vn n x) atTop (𝓝 (V x))) ∧
    (∀ K : Set ℝ, K ⊆ Ici 0 → IsCompact K →
      TendstoUniformlyOn Wn W atTop K ∧ TendstoUniformlyOn Vn V atTop K)  := by sorry
