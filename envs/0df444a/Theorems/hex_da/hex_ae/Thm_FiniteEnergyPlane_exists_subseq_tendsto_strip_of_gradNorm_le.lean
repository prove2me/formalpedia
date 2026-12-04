-- Prove2me | Theorems.hex_da.hex_ae.Thm_FiniteEnergyPlane_exists_subseq_tendsto_strip_of_gradNorm_le
-- name    : FiniteEnergyPlane.exists_subseq_tendsto_strip_of_gradNorm_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T12:02:55.001468+00:00
-- url     : https://prove2.me/theorems/daae2529-9d5a-52a9-ab6c-ebcdacb0bd70
-- title:
--   Compactness of pseudoholomorphic half-strips with both edges on a totally real disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact form $\lambda$ and contact planes $\xi$, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J$ the associated almost complex structure on $\mathbb{R}^4\setminus\{0\}=\mathbb{R}\times S$. Let $e$ embed the disk of radius $\rho>1$ into $S$, and let $K\subset B_\rho$ be a compact set of parameters on which the characteristic field of $e$ has no zero. For a map $v$ we write $|\nabla v|=|D(a\circ v)|+|D(\operatorname{pr}\circ v)|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$.
--
--   Write $\Sigma=\{z\in\mathbb{C}: 0\le\operatorname{Im}z\le\pi\}$ for the closed strip and $\mathring\Sigma$ for the open one.
--
--   Let $R_k\to\infty$ and let $v_k$ be smooth and nonvanishing on the closed half-strip $\{z\in\Sigma:\operatorname{Re}z<R_k\}$, $\tilde J$-holomorphic on its interior, with both edges mapped into $e(K)$:
--   $$v_k(x)\in e(K),\qquad v_k(x+i\pi)\in e(K)\qquad(x\in\mathbb{R},\ x<R_k),$$
--   and with $|\nabla v_k|\le C$ on the interior. Then there are a subsequence $v_{k_j}$ and a map $w:\Sigma\to\mathbb{R}^4\setminus\{0\}$, smooth on $\Sigma$, $\tilde J$-holomorphic on $\mathring\Sigma$, with $w(x),w(x+i\pi)\in e(K)$ for all real $x$ and $|\nabla w|\le C$ on $\mathring\Sigma$, such that for every compact $Q\subset\Sigma$ and every $m$, the $m$-th derivatives of $v_{k_j}$ within $\Sigma$ converge uniformly on $Q$ to those of $w$.
--
--   Role: the compactness statement for pseudoholomorphic strips with totally real boundary used near a boundary puncture of a finite-energy disk (Hofer 1993, Theorem 32); the strip counterpart of `FiniteEnergyPlane.exists_subseq_tendsto_halfPlane_of_gradNorm_le`.
--
--   **Formalization Note** $\Sigma$ is `{z | 0 ≤ z.im ∧ z.im ≤ π}`; the derivatives are `iteratedFDerivWithin ℝ m (v k) Σ`; $|\nabla v|$ is `gradNorm H v`. The hypotheses on $v_k$ are only required on $\{\operatorname{Re}z<R_k\}$.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, proof of Theorem 32

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- `C^∞_loc` compactness of `J̃`-holomorphic half-strips with both edges on `e(K)`, up to the
edges. Let `e` embed the disk of radius `ρ > 1` into `S`, and let `K ⊆ B_ρ` be compact with no
zero of the characteristic field of `e`. Let `R k → ∞` and let `v k` be smooth and nonvanishing on
the closed half-strip `{0 ≤ Im z ≤ π, Re z < R k}`, `J̃`-holomorphic on its interior, with both
edges `x` and `x + iπ` (`x < R k` real) mapped into `e(K)`, and `|∇v k| ≤ C` on the interior. Then a
subsequence converges, with all derivatives taken within the closed strip `{0 ≤ Im z ≤ π}`,
uniformly on every compact subset of the closed strip, to a map `w` that is smooth and
nonvanishing on the closed strip, `J̃`-holomorphic on the open strip, maps both edges into
`e(K)`, and satisfies `|∇w| ≤ C` on the open strip. -/
theorem exists_subseq_tendsto_strip_of_gradNorm_le (H : V 1 → ℝ)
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
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V 1,
      ContDiffOn ℝ ∞ w {z | 0 ≤ z.im ∧ z.im ≤ π} ∧
      (∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → w z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ z.im < π} w ∧
      (∀ x : ℝ, w x ∈ e '' K ∧ w (x + π * Complex.I) ∈ e '' K) ∧
      (∀ z : ℂ, 0 < z.im → z.im < π → gradNorm H w z ≤ C) ∧
      ∀ Q ⊆ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π}, IsCompact Q → ∀ m : ℕ, TendstoUniformlyOn
        (fun j => iteratedFDerivWithin ℝ m (v (φ j)) {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π})
        (iteratedFDerivWithin ℝ m w {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π}) atTop Q := by
  sorry

end FiniteEnergyPlane
