-- Prove2me | Theorems.hex_73.hex_28.Thm_FiniteEnergyPlane_dlambdaEnergy_eq_zero_of_tendsto_fderiv
-- name    : FiniteEnergyPlane.dlambdaEnergy_eq_zero_of_tendsto_fderiv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T11:46:00.561748+00:00
-- url     : https://prove2.me/theorems/73281238-b8dc-5b9a-a0af-bffb49a94434
-- title:
--   Vanishing dλ-energy passes to pointwise C¹ limits
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level with contact form $\lambda$ and contact planes $\xi$, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J$ the associated almost complex structure on $\mathbb{R}^{2n+2}\setminus\{0\}=\mathbb{R}\times S$. For a map $w$ we write $a=a\circ w$ for its $\mathbb{R}$-coordinate, $\operatorname{pr}\circ w$ for its radial projection onto $S$, and $|\nabla w|=|D(a\circ w)|+|D(\operatorname{pr}\circ w)|$.
--
--   Let $U\subset\mathbb{C}$ be open and let $f_k,w:\mathbb{C}\to\mathbb{R}^{2n+2}$ be maps such that for all large $k$ the map $f_k$ is differentiable at every point of $U$, $w$ is differentiable and nonvanishing on $U$, and for every $z\in U$
--   $$f_k(z)\to w(z),\qquad Df_k(z)\to Dw(z)\qquad(k\to\infty).$$
--   If $\int_U f_k^*d\lambda\to0$, then $\int_U w^*d\lambda=0$.
--
--   Role: passes the vanishing of the $d\lambda$-energy to limits of rescaled or shifted pseudoholomorphic maps.
--
--   **Formalization Note** $\int_U f^*d\lambda$ is `dlambdaEnergy H U f`, the lower Lebesgue integral of the positive part of $\omega_0(\partial_s(\operatorname{pr}\circ f),\partial_t(\operatorname{pr}\circ f))$; so it lies in $[0,\infty]$ for any $f$. The derivatives are `fderiv ℝ`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, proof of Theorem 32

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Vanishing `dλ`-energy passes to `C¹` limits. Let `U ⊆ ℂ` be open, and let `f k`, `w` be maps
`ℂ → ℝ^{2n+2}` such that eventually every `f k` is differentiable on `U`, `w` is differentiable and
nonvanishing on `U`, and `f k (z) → w z`, `Df k (z) → Dw(z)` at every `z ∈ U`. If the `dλ`-energies
of `f k` on `U` tend to `0`, then the `dλ`-energy of `w` on `U` is `0`. -/
theorem dlambdaEnergy_eq_zero_of_tendsto_fderiv {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (U : Set ℂ) (hU : IsOpen U)
    (f : ℕ → ℂ → V n) (w : ℂ → V n)
    (hf : ∀ᶠ k in atTop, ∀ z ∈ U, DifferentiableAt ℝ (f k) z)
    (hw : ∀ z ∈ U, DifferentiableAt ℝ w z) (hw₀ : ∀ z ∈ U, w z ≠ 0)
    (hlim : ∀ z ∈ U, Tendsto (fun k => f k z) atTop (𝓝 (w z)))
    (hdlim : ∀ z ∈ U, Tendsto (fun k => fderiv ℝ (f k) z) atTop (𝓝 (fderiv ℝ w z)))
    (hE : Tendsto (fun k => dlambdaEnergy H U (f k)) atTop (𝓝 0)) :
    dlambdaEnergy H U w = 0 := by
  sorry

end FiniteEnergyPlane
