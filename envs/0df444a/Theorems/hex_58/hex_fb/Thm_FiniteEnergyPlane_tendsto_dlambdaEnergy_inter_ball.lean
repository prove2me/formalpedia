-- Prove2me | Theorems.hex_58.hex_fb.Thm_FiniteEnergyPlane_tendsto_dlambdaEnergy_inter_ball
-- name    : FiniteEnergyPlane.tendsto_dlambdaEnergy_inter_ball
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T13:36:36.679387+00:00
-- url     : https://prove2.me/theorems/58fb6562-2c09-50e1-a9a0-5891d15bfa5f
-- title:
--   The dλ-energy near a point tends to zero
-- statement:
--   Let $u:\mathbb{C}\to\mathbb{R}^{2n+2}$, let $s\subseteq\mathbb{C}$ be measurable and $c\in\mathbb{C}$, and assume $\int_{s\cap B(c,1)}u^*d\lambda<\infty$. Then
--   $$\int_{s\cap B(c,r)}u^*d\lambda\ \longrightarrow\ 0\qquad(r\to0^+).$$
--
--   Role: energy at a puncture, interior or on the boundary, cannot concentrate.
--
--   **Formalization Note** The $d\lambda$-energy is `dlambdaEnergy H _ u`, the `ℝ≥0∞`-valued integral of the positive part of $\omega_0(\partial_s w,\partial_t w)$ with $w=\operatorname{pr}\circ u$; the limit is along `𝓝[>] 0`.
-- source:
--   Standard (continuity of measure); used toward H. Hofer, Invent. Math. 114 (1993), Section 3.3

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

/-- The `dλ`-energy concentrated near a point tends to zero. If `s ⊆ ℂ` is measurable and the
`dλ`-energy of `u` on `s ∩ B(c, 1)` is finite, then the `dλ`-energy of `u` on `s ∩ B(c, r)` tends
to `0` as `r → 0⁺`. -/
theorem tendsto_dlambdaEnergy_inter_ball {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (s : Set ℂ)
    (hs : MeasurableSet s) (c : ℂ) (h1 : dlambdaEnergy H (s ∩ ball c 1) u ≠ ⊤) :
    Tendsto (fun r : ℝ => dlambdaEnergy H (s ∩ ball c r) u) (𝓝[>] 0) (𝓝 0) := by
  sorry

end FiniteEnergyPlane
