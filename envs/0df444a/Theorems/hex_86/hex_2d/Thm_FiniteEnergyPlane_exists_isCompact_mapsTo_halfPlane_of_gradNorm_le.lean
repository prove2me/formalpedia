-- Prove2me | Theorems.hex_86.hex_2d.Thm_FiniteEnergyPlane_exists_isCompact_mapsTo_halfPlane_of_gradNorm_le
-- name    : FiniteEnergyPlane.exists_isCompact_mapsTo_halfPlane_of_gradNorm_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T18:31:53.488209+00:00
-- url     : https://prove2.me/theorems/862d100d-0f5a-529d-b41e-3e559c2e3e83
-- title:
--   Half-disk maps with boundary on a star-shaped level and bounded gradient stay in a compact set away from the origin
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level. Let $R_k\to\infty$, and for each $k$ let $v_k$ be $C^1$ and nonvanishing on the closed half-disk $\{\operatorname{Im}z\ge0,\ |z|<R_k\}$, with
--   $$v_k(x)\in S\ \ (x\in\mathbb{R},\ |x|<R_k),\qquad |\nabla v_k|\le 2\ \text{ on the interior}.$$
--   Then for every compact set $Q$ in the closed upper half-plane there is a compact set $K'\subset\mathbb{R}^{2n+2}\setminus\{0\}$ such that $v_k(Q)\subseteq K'$ for all sufficiently large $k$.
--
--   Here $|\nabla v(z)|=\|D(a\circ v)(z)\|+\|D(\operatorname{pr}\circ v)(z)\|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$.
--
--   Role: keeps half-disk maps with boundary on $S$ and bounded gradient inside a fixed compact part of the symplectization over compact parts of the closed half-plane, so that limits stay away from the origin.
--
--   **Formalization Note** $|\nabla v|$ is `gradNorm H v`, used at interior points only; "$K'\subset\mathbb{R}^{2n+2}\setminus\{0\}$" is `K' ⊆ {y | y ≠ 0}`, and "for all large $k$" is `∀ᶠ k in atTop`.
-- source:
--   Toward H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Section 3.3, proof of Theorem 32

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Images of half-disk maps with boundary on `S` and bounded gradient stay in a fixed compact subset of
`ℝ²ⁿ⁺² \ {0}` over every compact part of the closed upper half-plane. Let `R k → ∞` and let `v k` be `C¹`
and nonvanishing on the closed half-disk `{0 ≤ Im z, |z| < R k}`, with real boundary points mapped into
`S = H⁻¹(1)` and `|∇v k| ≤ 2` on the interior. Then for every compact `Q` in the closed upper half-plane
there is a compact set `K'` not containing `0` such that `v k` maps `Q` into `K'` for all large `k`. -/
theorem exists_isCompact_mapsTo_halfPlane_of_gradNorm_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (v : ℕ → ℂ → V n) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ 1 (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ energySurface H)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2) :
    ∀ Q ⊆ {z : ℂ | 0 ≤ z.im}, IsCompact Q → ∃ K' : Set (V n), IsCompact K' ∧
      K' ⊆ {y | y ≠ 0} ∧ ∀ᶠ k in atTop, Set.MapsTo (v k) Q K' := by
  sorry

end FiniteEnergyPlane
