-- Prove2me | Theorems.hex_a8.hex_a6.Thm_RefractedLevy2010_Bridges_strongApproxRootPairConvergence
-- name    : RefractedLevy2010.Bridges.strongApproxRootPairConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:47:10.250944+00:00
-- url     : https://prove2.me/theorems/a8a64aa2-1e12-536a-9849-d08dff8133dc
-- title:
--   Both inverse roots converge under strong approximation
-- statement:
--   Apply the positive-level exit transforms to the original and shifted drivers, and put a fixed Laplace parameter between the two limiting roots.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 600000

theorem RefractedLevy2010.Bridges.strongApproxRootPairConvergence {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ) (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ) (Xn : ∀ n, SpectrallyNegativeLevy P (𝓕n n))
    (hA : StrongApprox X Xn δ) (q : ℝ) (hq : 0 < q)
    (p r : ℝ) (hp : IsRoot X.ψ q p) (hr : IsRoot (fun θ => X.ψ θ-δ*θ) q r)
    (pn rn : ℕ → ℝ) (hpn : ∀ n, IsRoot (Xn n).ψ q (pn n))
    (hrn : ∀ n, IsRoot (fun θ => (Xn n).ψ θ-δ*θ) q (rn n)) :
    Tendsto pn atTop (𝓝 p) ∧ Tendsto rn atTop (𝓝 r) ∧ 0 < p ∧ p < r ∧
    ∃ s : ℝ, 0 ≤ s ∧ s < r ∧ q < X.ψ s ∧ (∀ᶠ n in atTop, q < (Xn n).ψ s) ∧
      Tendsto (fun n => (Xn n).ψ s) atTop (𝓝 (X.ψ s))  := by sorry
