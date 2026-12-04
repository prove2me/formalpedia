-- Prove2me | Theorems.hex_4e.hex_a8.Thm_FiniteEnergyPlane_exists_subseq_tendsto_halfPlane_of_gradNorm_le
-- name    : FiniteEnergyPlane.exists_subseq_tendsto_halfPlane_of_gradNorm_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T17:44:25.191881+00:00
-- url     : https://prove2.me/theorems/4ea867b9-6b7d-552d-9d42-83575167a0f6
-- title:
--   Compactness up to the boundary for pseudoholomorphic half-disks with boundary on a surface transverse to the Reeb field
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, with associated almost complex structure $\tilde J$ on $\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk of radius $\rho>1$ into $S$, and let $K\subset B_\rho$ be a compact set of parameters on which the characteristic field of $e$ has no zero.
--
--   Let $R_k\to\infty$, and for each $k$ let $v_k$ be smooth and nonvanishing on the closed half-disk $\{\operatorname{Im}z\ge0,\ |z|<R_k\}$ and $\tilde J$-holomorphic on its interior, with
--   $$v_k(x)\in e(K)\ \ (x\in\mathbb{R},\ |x|<R_k),\qquad |\nabla v_k|\le 2\ \text{ on the interior}.$$
--   Then there are a subsequence $(v_{k_j})$ and a map $w$, smooth and nonvanishing on the closed upper half-plane $\overline{\mathbb{H}}$ and $\tilde J$-holomorphic on $\mathbb{H}$, such that for every $m\ge0$ the $m$-th derivatives of $v_{k_j}$ converge to those of $w$ uniformly on every compact subset of $\overline{\mathbb{H}}$, all derivatives being taken within $\overline{\mathbb{H}}$.
--
--   Here $|\nabla v(z)|=\|D(a\circ v)(z)\|+\|D(\operatorname{pr}\circ v)(z)\|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$.
--
--   Role: the boundary counterpart, on the closed upper half-plane, of $C^\infty_{\mathrm{loc}}$ compactness for $\tilde J$-holomorphic curves with bounded gradient on growing discs.
--
--   **Formalization Note** $|\nabla v|$ is `gradNorm H v`, used at interior points only. Derivatives are `iteratedFDerivWithin ℝ m · {z | 0 ≤ z.im}` for both $v_{k_j}$ and $w$; at a point of norm $<R_k$ this agrees with the derivative within the half-disk.
-- source:
--   Toward H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Section 3.3, proof of Theorem 32

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- `C^∞_loc` compactness of `J̃`-holomorphic half-disks with boundary on `e(K)`, up to the real
axis. Let `e` embed the disk of radius `ρ > 1` into `S`, and let `K ⊆ B_ρ` be compact with no zero
of the characteristic field of `e`. Let `R k → ∞` and let `v k` be smooth and nonvanishing on the
closed half-disk `{0 ≤ Im z, |z| < R k}`, `J̃`-holomorphic on its interior, with real boundary
points mapped into `e(K)` and `|∇v k| ≤ 2` on the interior. Then a subsequence converges, with all
derivatives taken within the closed upper half-plane, uniformly on every compact subset of the
closed upper half-plane, to a map `w` that is smooth and nonvanishing on the closed upper
half-plane and `J̃`-holomorphic on the open upper half-plane. -/
theorem exists_subseq_tendsto_halfPlane_of_gradNorm_le (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (v : ℕ → ℂ → V 1) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ ‖z‖ < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ e '' K)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℂ → V 1, ContDiffOn ℝ ∞ w {z | 0 ≤ z.im} ∧
      (∀ z : ℂ, 0 ≤ z.im → w z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} w ∧
      ∀ Q ⊆ {z : ℂ | 0 ≤ z.im}, IsCompact Q → ∀ m : ℕ, TendstoUniformlyOn
        (fun j => iteratedFDerivWithin ℝ m (v (φ j)) {z | 0 ≤ z.im})
        (iteratedFDerivWithin ℝ m w {z | 0 ≤ z.im}) atTop Q := by
  sorry

end FiniteEnergyPlane
