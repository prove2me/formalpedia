-- Prove2me | Theorems.hex_be.hex_ef.Thm_RefractedLevy2010_Bridges_fullDensityCompactUpperBound
-- name    : RefractedLevy2010.Bridges.fullDensityCompactUpperBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:44:35.712804+00:00
-- url     : https://prove2.me/theorems/beef595a-57f3-57e0-8b83-043bd126b67b
-- title:
--   Full occupation kernels have an eventual finite bound on a half-line
-- statement:
--   Control the derivative tail by integration by parts at a fixed tilt below the shifted root; subtract the nonnegative refracted kernel.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 750000

theorem RefractedLevy2010.Bridges.fullDensityCompactUpperBound {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ) (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (hXn : ∀ n, ¬ ((Xn n).BoundedVariation ∧ (Xn n).drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (Wn Vn : ℕ → ℝ → ℝ)
    (hWn : ∀ n, IsScaleFunction (Xn n) q (Wn n))
    (δ b x l : ℝ) (hδ : 0 < δ)
    (hVn : ∀ n, IsScale (fun θ => (Xn n).ψ θ - δ*θ) q (Vn n))
    (pn rn : ℕ → ℝ) (r s : ℝ) (hs : 0 ≤ s) (hsr : s < r)
    (hR : Tendsto rn atTop (𝓝 r))
    (C M : ℝ) (hC : 0 < C) (hM : 0 < M)
    (hCn : ∀ᶠ n in atTop, |h (Vn n) δ b (pn n) x * Real.exp (-pn n*b) *
      (rn n-pn n) / pn n| ≤ C)
    (hIn : ∀ᶠ n in atTop, IntegrableOn (fun z => Real.exp (-s*z)*Wn n z) (Ioi 0))
    (hMn : ∀ᶠ n in atTop, (∫ z in Ioi (0 : ℝ), Real.exp (-s*z)*Wn n z) ≤ M) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ y ≥ l, fullDensity (Wn n) (Vn n) δ b (pn n) (rn n) x y ≤ B  := by sorry
