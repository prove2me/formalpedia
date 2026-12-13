-- Prove2me | Theorems.hex_d2.hex_1a.Thm_RefractedLevy2010_Bridges_profitableDownDensityLimit
-- name    : RefractedLevy2010.Bridges.profitableDownDensityLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:52:20.904066+00:00
-- url     : https://prove2.me/theorems/d21ade97-6049-511e-8642-052ceea25ffe
-- title:
--   Pointwise limit of the lower-killed density in the profitable case
-- statement:
--   Evaluate the two derivative-tail coefficients at the vanishing root, then control the boundary observation level separately.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 850000

theorem RefractedLevy2010.Bridges.profitableDownDensityLimit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ) (hδ : Standing X δ) (hb : 0 ≤ b)
    (qn rn : ℕ → ℝ) (hqn : ∀ n, 0 ≤ qn n) (hr : ∀ n, 0 < rn n)
    (hr0 : Tendsto rn atTop (𝓝 0)) (hEq : ∀ n, X.ψ (rn n)-qn n = δ*rn n)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X 0 W)
    (Wn Vn : ℕ → ℝ → ℝ) (hWn : ∀ n, IsScaleFunction X (qn n) (Wn n))
    (hVn : ∀ n, IsScale (fun θ => X.ψ θ-δ*θ) (qn n) (Vn n))
    (hWpt : ∀ y, Tendsto (fun n => Wn n y) atTop (𝓝 (W y)))
    (hw : Tendsto (fun n => w (Wn n) (Vn n) δ b x 0) atTop (𝓝 (w W V δ b x 0)))
    (hk : ∀ y, Tendsto (fun n => kernel (Wn n) (Vn n) δ b x y) atTop (𝓝 (kernel W V δ b x y)))
    (hDen : 0 < δ⁻¹-W b) :
    let d (y : ℝ) := if 0 ≤ y then
      w W V δ b x 0/(δ⁻¹-W b)*(if b ≤ y then δ⁻¹ else δ⁻¹-W (b-y)) -
        kernel W V δ b x y else 0
    (∀ y, Tendsto (fun n => downDensity (Wn n) (Vn n) δ b (rn n) x y) atTop (𝓝 (d y))) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y, downDensity (Wn n) (Vn n) δ b (rn n) x y ≤ C)  := by sorry
