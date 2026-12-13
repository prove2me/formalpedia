-- Prove2me | Theorems.hex_ad.hex_84.Thm_RefractedLevy2010_Bridges_bvScalePairDiscountConvergence
-- name    : RefractedLevy2010.Bridges.bvScalePairDiscountConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:10:04.952567+00:00
-- url     : https://prove2.me/theorems/ad846e5b-e7d7-51a7-b607-4f24b6c34a8f
-- title:
--   Both bounded-variation scale functions converge as discount varies
-- statement:
--   The exact origin values are invariant under discount and compact spatial convergence follows from monotone pointwise scale limits.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 650000

theorem RefractedLevy2010.Bridges.bvScalePairDiscountConvergence {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q Q : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) (hq : 0 ≤ q) (hQ : q ≤ Q)
    (qn : ℕ → ℝ) (hqn : ∀ n, 0 ≤ qn n ∧ qn n ≤ Q) (hLim : Tendsto qn atTop (𝓝 q))
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction X (qn n) (Wn n))
    (hVn : ∀ n, IsScale (fun θ => X.ψ θ-δ*θ) (qn n) (Vn n)) :
    (∀ x, Tendsto (fun n => Wn n x) atTop (𝓝 (W x))) ∧
    (∀ x, Tendsto (fun n => Vn n x) atTop (𝓝 (V x))) ∧
    ∀ K : Set ℝ, K ⊆ Ici 0 → IsCompact K →
      TendstoUniformlyOn Wn W atTop K ∧ TendstoUniformlyOn Vn V atTop K  := by sorry
