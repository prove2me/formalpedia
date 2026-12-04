-- Prove2me | Theorems.hex_bd.hex_a4.Thm_FiniteEnergyPlane_exists_isCompact_mapsTo_strip_of_gradNorm_le
-- name    : FiniteEnergyPlane.exists_isCompact_mapsTo_strip_of_gradNorm_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T13:18:48.224013+00:00
-- url     : https://prove2.me/theorems/bda4f6a0-0b9a-5dfb-b255-dbe20dbcf99f
-- title:
--   Half-strip maps with lower edge on a star-shaped level and bounded gradient stay in a compact set away from the origin
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level. Let $R_k\in\mathbb{R}$, $C\in\mathbb{R}$, and for each $k$ let $v_k$ be $C^1$ and nonvanishing on the closed half-strip $D_k=\{0\le\operatorname{Im}z\le\pi,\ \operatorname{Re}z<R_k\}$, with
--   $$v_k(x)\in S\ \ (x\in\mathbb{R},\ x<R_k),\qquad |\nabla v_k|\le C\ \text{ on } \{0<\operatorname{Im}z<\pi,\ \operatorname{Re}z<R_k\}.$$
--   Then there is one compact set $K'\subset\mathbb{R}^{2n+2}\setminus\{0\}$ with $v_k(D_k)\subseteq K'$ for every $k$.
--
--   Here $|\nabla v(z)|=\|D(a\circ v)(z)\|+\|D(\operatorname{pr}\circ v)(z)\|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$.
--
--   Role: keeps half-strip maps with lower edge on $S$ and bounded gradient inside a fixed compact part of the symplectization, so that limits of such maps stay away from the origin.
--
--   **Formalization Note** $|\nabla v|$ is `gradNorm H v`, used at points of the open half-strip only; "$K'\subset\mathbb{R}^{2n+2}\setminus\{0\}$" is `K' ⊆ {y | y ≠ 0}`. Only the lower edge $\operatorname{Im}z=0$ is assumed to lie on $S$.
-- source:
--   Toward H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Section 3.3, proof of Theorem 32

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Images of half-strips with the lower edge on `S` stay in a fixed compact set away from `0`.
Let `v k` be `C¹` and nonvanishing on the closed half-strip `{0 ≤ Im z ≤ π, Re z < R k}`, map the
lower edge `x < R k` into the level `S = H⁻¹(1)`, and satisfy `|∇v k| ≤ C` on the open half-strip.
Then one compact set `K' ⊆ ℝ²ⁿ⁺² \ {0}` contains the image of every `v k`. -/
theorem exists_isCompact_mapsTo_strip_of_gradNorm_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (v : ℕ → ℂ → V n) (R : ℕ → ℝ)
    (hv : ∀ k, ContDiffOn ℝ 1 (v k) {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → z.re < R k → v k z ≠ 0)
    (hb : ∀ k, ∀ x : ℝ, x < R k → v k x ∈ energySurface H)
    (C : ℝ) (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → z.im < π → z.re < R k → gradNorm H (v k) z ≤ C) :
    ∃ K' : Set (V n), IsCompact K' ∧ K' ⊆ {y | y ≠ 0} ∧
      ∀ k, Set.MapsTo (v k) {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < R k} K' := by
  sorry

end FiniteEnergyPlane
