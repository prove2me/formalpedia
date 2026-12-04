-- Prove2me | Theorems.hex_ab.hex_17.Thm_FiniteEnergyPlane_eq_of_strip_dlambdaEnergy_eq_zero
-- name    : FiniteEnergyPlane.eq_of_strip_dlambdaEnergy_eq_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T10:40:47.177481+00:00
-- url     : https://prove2.me/theorems/ab17d43c-5b3b-59bd-bb1c-32875f1ae9d5
-- title:
--   A pseudoholomorphic strip with edges on the level set and vanishing dλ-energy is constant
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level with contact form $\lambda$ and contact planes $\xi$, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J$ the associated almost complex structure on $\mathbb{R}^{2n+2}\setminus\{0\}=\mathbb{R}\times S$. For a map $w$ we write $a=a\circ w$ for its $\mathbb{R}$-coordinate, $\operatorname{pr}\circ w$ for its radial projection onto $S$, and $|\nabla w|=|D(a\circ w)|+|D(\operatorname{pr}\circ w)|$.
--
--   Write $\Sigma=\{z\in\mathbb{C}: 0\le\operatorname{Im}z\le\pi\}$ for the closed strip and $\mathring\Sigma$ for the open one.
--
--   Let $w:\Sigma\to\mathbb{R}^{2n+2}\setminus\{0\}$ be smooth, $\tilde J$-holomorphic on $\mathring\Sigma$, with both edges on $\{0\}\times S$:
--   $$w(x)\in S,\qquad w(x+i\pi)\in S\qquad(x\in\mathbb{R}),$$
--   and with $|\nabla w|\le C$ on $\mathring\Sigma$. If
--   $$\int_{\mathring\Sigma}w^*d\lambda=0,$$
--   then $w$ is constant on $\Sigma$.
--
--   Role: rules out non-constant limits of a finite-energy disk near a boundary puncture; the strip counterpart of the half-plane statement `FiniteEnergyPlane.eq_of_halfPlane_dlambdaEnergy_eq_zero`.
--
--   **Formalization Note** The strip is `{z | 0 ≤ z.im ∧ z.im ≤ π}`, the open strip `{z | 0 < z.im ∧ z.im < π}`. $S$ is `energySurface H`, $|\nabla w|$ is `gradNorm H w`, and $\int w^*d\lambda$ is `dlambdaEnergy H` on the open strip. No finiteness of Hofer's energy is assumed.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, proof of Theorem 32

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A `J̃`-holomorphic strip with both edges on `{0} × S`, bounded gradient and vanishing
`dλ`-energy is constant. Let `w` be smooth and nonvanishing on the closed strip
`{0 ≤ Im z ≤ π}`, `J̃`-holomorphic on the open strip, with `w(x) ∈ S` and `w(x + iπ) ∈ S` for
real `x`, and `|∇w|` bounded on the open strip. If the `dλ`-energy of `w` on the open strip is
`0`, then `w` is constant on the closed strip. -/
theorem eq_of_strip_dlambdaEnergy_eq_zero {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (w : ℂ → V n)
    (hw : ContDiffOn ℝ ∞ w {z | 0 ≤ z.im ∧ z.im ≤ π})
    (hw₀ : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → w z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ z.im < π} w)
    (hS : ∀ x : ℝ, w x ∈ energySurface H ∧ w (x + π * Complex.I) ∈ energySurface H) (C : ℝ)
    (hgrad : ∀ z : ℂ, 0 < z.im → z.im < π → gradNorm H w z ≤ C)
    (hzero : dlambdaEnergy H {z | 0 < z.im ∧ z.im < π} w = 0) :
    ∀ z₁ z₂ : ℂ, 0 ≤ z₁.im → z₁.im ≤ π → 0 ≤ z₂.im → z₂.im ≤ π → w z₁ = w z₂ := by
  sorry

end FiniteEnergyPlane
