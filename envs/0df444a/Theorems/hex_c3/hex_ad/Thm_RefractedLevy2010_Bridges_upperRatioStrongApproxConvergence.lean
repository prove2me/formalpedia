-- Prove2me | Theorems.hex_c3.hex_ad.Thm_RefractedLevy2010_Bridges_upperRatioStrongApproxConvergence
-- name    : RefractedLevy2010.Bridges.upperRatioStrongApproxConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:59:33.454656+00:00
-- url     : https://prove2.me/theorems/c3ad3810-2ab6-5081-9c57-45bda90be2d8
-- title:
--   Refracted scale quotient converges under strong bounded-variation approximation
-- statement:
--   Refracted scale quotient converges under strong bounded-variation approximation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000

theorem RefractedLevy2010.Bridges.upperRatioStrongApproxConvergence {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b a x q : ℝ) (hδ : Standing X δ) (hq : 0 < q)
    (hUBV : ¬ X.BoundedVariation)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ) (Xn : ∀ n,SpectrallyNegativeLevy P (𝓕n n))
    (hA : StrongApprox X Xn δ)
    (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction (Xn n) q (Wn n))
    (hVn : ∀ n, IsScale (fun θ => (Xn n).ψ θ-δ*θ) q (Vn n)) :
    Tendsto (fun n => w (Wn n) (Vn n) δ b x 0/w (Wn n) (Vn n) δ b a 0) atTop
      (𝓝 (w W V δ b x 0 / w W V δ b a 0))  := by sorry
