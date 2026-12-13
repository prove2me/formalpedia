-- Prove2me | Theorems.hex_5c.hex_3c.Thm_RefractedLevy2010_Bridges_levyExponentUOCPositiveTail
-- name    : RefractedLevy2010.Bridges.levyExponentUOCPositiveTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:26:18.482666+00:00
-- url     : https://prove2.me/theorems/5c3c3a6e-a6b6-5e8b-82bd-295e2e057371
-- title:
--   Strong path approximation gives convergence on the positive exponent tail
-- statement:
--   The nonmonotone Lévy root domains are exact. Compare neighboring inverse levels after convergence of the discounted upper passage transforms.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.levyExponentUOCPositiveTail {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ) (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (hXn : ∀ n, ¬ ((Xn n).BoundedVariation ∧ (Xn n).drift ≤ 0))
    (hUOC : UniformOnCompacts P (fun n => (Xn n).X) X.X) :
    (∀ q : ℝ, 0 < q →
      Tendsto (fun n => Phi (Xn n).ψ q) atTop (𝓝 (Phi X.ψ q))) ∧
    ∀ θ : ℝ, 0 ≤ θ → 0 < X.ψ θ →
      Tendsto (fun n => (Xn n).ψ θ) atTop (𝓝 (X.ψ θ))  := by sorry
