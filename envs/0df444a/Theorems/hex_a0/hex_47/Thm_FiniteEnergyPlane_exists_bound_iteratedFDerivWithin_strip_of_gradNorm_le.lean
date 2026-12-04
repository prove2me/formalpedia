-- Prove2me | Theorems.hex_a0.hex_47.Thm_FiniteEnergyPlane_exists_bound_iteratedFDerivWithin_strip_of_gradNorm_le
-- name    : FiniteEnergyPlane.exists_bound_iteratedFDerivWithin_strip_of_gradNorm_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T13:30:42.107945+00:00
-- url     : https://prove2.me/theorems/a0474df3-8ee7-5d9d-901c-014a32940e35
-- title:
--   Uniform C^m bounds up to both edges for pseudoholomorphic half-strips with edges on a surface transverse to the Reeb field
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, with associated almost complex structure $\tilde J$ on $\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk of radius $\rho>1$ into $S$, and let $K\subset B_\rho$ be a compact set of parameters on which the characteristic field of $e$ has no zero.
--
--   Let $R_k\to\infty$ and $C\in\mathbb{R}$, and for each $k$ let $v_k$ be smooth and nonvanishing on the closed half-strip $\{0\le\operatorname{Im}z\le\pi,\ \operatorname{Re}z<R_k\}$ and $\tilde J$-holomorphic on the open half-strip $\{0<\operatorname{Im}z<\pi,\ \operatorname{Re}z<R_k\}$, with
--   $$v_k(x)\in e(K),\quad v_k(x+i\pi)\in e(K)\ \ (x\in\mathbb{R},\ x<R_k),\qquad |\nabla v_k|\le C\ \text{ on the open half-strip}.$$
--   Then for every compact set $Q$ in the closed strip $\bar\Sigma=\{0\le\operatorname{Im}z\le\pi\}$ and every $m\ge0$ there is $M$ with
--   $$\|D^m v_k(z)\|\le M\qquad(z\in Q)$$
--   for all sufficiently large $k$, the derivatives being taken within $\bar\Sigma$.
--
--   Here $|\nabla v(z)|=\|D(a\circ v)(z)\|+\|D(\operatorname{pr}\circ v)(z)\|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$.
--
--   Role: uniform higher-derivative bounds, up to both edges, for $\tilde J$-holomorphic half-strips with bounded gradient and edges on a surface transverse to the Reeb field; the input for $C^\infty_{\rm loc}$ compactness of such half-strips.
--
--   **Formalization Note** $|\nabla v|$ is `gradNorm H v`, used at points of the open half-strip only. Derivatives are `iteratedFDerivWithin ℝ m (v k) {z | 0 ≤ z.im ∧ z.im ≤ π}`, and "for all sufficiently large $k$" is `∀ᶠ k in atTop`.
-- source:
--   Toward H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Section 3.3, proof of Theorem 32

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform `C^m` bounds up to both edges for `J̃`-holomorphic half-strips with both edges on
`e(K)`. Under the hypotheses of `exists_subseq_tendsto_strip_of_gradNorm_le` (half-strips
`{0 ≤ Im z ≤ π, Re z < R k}` with `R k → ∞`, smooth, nonvanishing, `J̃`-holomorphic inside, both
edges in `e(K)`, `|∇v k| ≤ C` inside), for every compact subset `Q` of the closed strip
`{0 ≤ Im z ≤ π}` and every `m`, the `m`-th derivatives of `v k` within the closed strip are bounded
on `Q` uniformly in all large `k`. -/
theorem exists_bound_iteratedFDerivWithin_strip_of_gradNorm_le (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → z.re < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J)
      {z | 0 < z.im ∧ z.im < π ∧ z.re < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, x < R k → v k x ∈ e '' K ∧ v k (x + π * Complex.I) ∈ e '' K)
    (C : ℝ) (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → z.im < π → z.re < R k → gradNorm H (v k) z ≤ C) :
    ∀ Q ⊆ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π}, IsCompact Q → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop,
      ∀ z ∈ Q, ‖iteratedFDerivWithin ℝ m (v k) {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π} z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
