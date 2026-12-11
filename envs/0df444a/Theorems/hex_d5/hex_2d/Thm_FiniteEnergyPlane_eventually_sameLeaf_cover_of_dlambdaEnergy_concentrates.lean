-- Prove2me | Theorems.hex_d5.hex_2d.Thm_FiniteEnergyPlane_eventually_sameLeaf_cover_of_dlambdaEnergy_concentrates
-- name    : FiniteEnergyPlane.eventually_sameLeaf_cover_of_dlambdaEnergy_concentrates
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T22:47:55.490553+00:00
-- url     : https://prove2.me/theorems/d52ddb3a-6c6d-5533-bc25-f5c48fc9fc15
-- title:
--   Disk boundary arcs near a point of energy concentration meet almost every leaf
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ and contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$. Let $P=(x,T)$ be a periodic Reeb orbit and $e$ a special spanning disk for $P$ with singular point $e(z_0)$. Let $K\subset D\setminus\{z_0\}$ be compact. Here $D$ is the closed unit disk and $\mathring D$ the open one.
--
--   Let $(u_k)$ be embedded $\tilde J$-holomorphic disks whose boundary loops $t\mapsto e(c_k(t))$ lie in $e(K)$ and have winding number $1$ around $e(z_0)$.
--
--   Let $z^*=e^{2\pi i t_0}$ and $\gamma>0$, and assume:
--   1. there is $r>0$ such that for every compact $K'\subset (D\cap B_r(z^*))\setminus\{z^*\}$ there is $M$ with $|\nabla u_k(z)|\le M$ for all $k$ and all $z\in K'\cap\mathring D$;
--   2. for every $\delta>0$, eventually $\int_{\mathring D\cap B_\delta(z^*)}u_k^*d\lambda>\gamma$.
--
--   Then for every $\delta>0$, for all large $k$ there is $\theta\in\mathbb{R}$ such that every circle point $e^{2\pi i(\theta+s)}$ with $0\le s\le 1-\delta$ lies on the characteristic leaf of $e$ through $c_k(t)$ for some $t$ with $|t-t_0|<\delta$.
--
--   Here $|\nabla u(z)|=\|D(a\circ u)(z)\|+\|D(\operatorname{pr}\circ u)(z)\|$ at interior points, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$; the $d\lambda$-energy of $u$ on $U$ is $\int_U u^*d\lambda$.
--
--   Role: at a boundary point where $d\lambda$-energy concentrates and the gradients stay bounded nearby, the boundary loops on short parameter intervals around that point sweep out all characteristic leaves except a set of arbitrarily small measure.
--
--   **Formalization Note** $|\nabla u|$ is `gradNorm`, used at points of the open disk only, and the $d\lambda$-energy is `dlambdaEnergy`. Lying on the same leaf is `SameLeaf e (c k t) (ccwLoop 1 (θ + s))`. The disk data are `IsEmbeddedHoloDisk`, `HasDiskBoundary` and `SameLeaf` of `FiniteEnergyPlane_SpanningDisk`, exactly as in `FiniteEnergyPlane.exists_gradNorm_le_near_boundary`. The unit circle is parametrized as `ccwLoop 1 t` $=e^{2\pi i t}$.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, Theorem 2.1

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Boundary loops near a boundary point where `dλ`-energy concentrates meet almost every leaf. Let `e`
be a special spanning disk and `K` a compact set of parameters in the closed unit disk not containing
`z₀`. Let `u k` be embedded `J̃`-holomorphic disks whose boundary loops `t ↦ e(c k t)` lie in `e(K)` and
wind once around `e z₀`. Let `z* = e^{2πi t₀}` and `γ > 0`. Assume that near `z*`, on every compact subset
of the closed disk minus `z*`, `|∇(u k)|` is bounded at the points of the open disk uniformly in `k`, and
that for every `δ > 0` the `dλ`-energy of `u k` on the open disk within distance `δ` of `z*` eventually
exceeds `γ`. Then for every `δ > 0`, eventually there is `θ` such that every circle point
`e^{2πi(θ + s)}` with `0 ≤ s ≤ 1 - δ` lies on the leaf of some `c k t` with `|t - t₀| < δ`. -/
theorem eventually_sameLeaf_cover_of_dlambdaEnergy_concentrates (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (t₀ γ : ℝ) (hγ : 0 < γ)
    (hbd : ∃ r > 0, ∀ Kc : Set ℂ, IsCompact Kc →
      Kc ⊆ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀} →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Kc ∩ ball (0 : ℂ) 1, gradNorm H (u k) z ≤ M)
    (hconc : ∀ δ > 0, ∀ᶠ k in atTop,
      ENNReal.ofReal γ < dlambdaEnergy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) δ) (u k)) :
    ∀ δ > 0, ∀ᶠ k in atTop, ∃ θ : ℝ, ∀ s ∈ Icc (0 : ℝ) (1 - δ),
      ∃ t ∈ Ioo (t₀ - δ) (t₀ + δ), SameLeaf e (c k t) (ccwLoop 1 (θ + s)) := by
  sorry

end FiniteEnergyPlane
