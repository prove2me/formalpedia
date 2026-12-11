-- Prove2me | Theorems.hex_d0.hex_fe.Thm_FiniteEnergyPlane_eventually_sameLeaf_cover_of_tendsto_smooth_limit
-- name    : FiniteEnergyPlane.eventually_sameLeaf_cover_of_tendsto_smooth_limit
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T10:04:45.332334+00:00
-- url     : https://prove2.me/theorems/d0fe0546-e07e-5ce5-93d7-2874556ba8bb
-- title:
--   Converging disk boundary arcs near a point of energy concentration meet almost every leaf
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ and contact planes $\xi$, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J$ the induced almost complex structure on the symplectization $\mathbb{R}\times S\cong\mathbb{R}^4\setminus\{0\}$. Let $P=(x,T)$ be a periodic Reeb orbit and $e$ a special spanning disk for $P$ with singular point $e(z_0)$. Let $K\subset D\setminus\{z_0\}$ be compact. Here $D$ is the closed unit disk and $\mathring D$ the open one.
--
--   Let $(u_k)$ be embedded $\tilde J$-holomorphic disks whose boundary loops $t\mapsto e(c_k(t))$ lie in $e(K)$ and have winding number $1$ around $e(z_0)$. Let $z^*=e^{2\pi i t_0}$, $\gamma>0$ and $0<s<r$, and assume:
--   1. $u_k\to v$ in $C^\infty_{loc}$ on $(D\cap B_r(z^*))\setminus\{z^*\}$ up to the unit circle, for a map $v$ on $(D\cap B_r(z^*))\setminus\{z^*\}$ that is smooth and nonvanishing there, $\tilde J$-holomorphic on $\mathring D\cap B_r(z^*)$ with finite Hofer energy $E(v;\mathring D\cap B_r(z^*))<\infty$, and maps $(\partial D\cap B_r(z^*))\setminus\{z^*\}$ into $e(K)$;
--   2. $v$ agrees on $(D\cap\bar B_s(z^*))\setminus\{z^*\}$ with a map $w$ that is smooth on $D\cap\bar B_s(z^*)$;
--   3. for every $\delta>0$, eventually $\int_{\mathring D\cap B_\delta(z^*)}u_k^*d\lambda>\gamma$.
--
--   Then for every $\delta>0$, for all large $k$ there is $\theta\in\mathbb{R}$ such that every circle point $e^{2\pi i(\theta+s')}$ with $0\le s'\le 1-\delta$ lies on the characteristic leaf of $e$ through $c_k(t)$ for some $t$ with $|t-t_0|<\delta$.
--
--   The $d\lambda$-energy of $u$ on $U$ is $\int_U u^*d\lambda$.
--
--   Role: when disks converge near a boundary point to a limit that is smooth at that point, while a definite amount of $d\lambda$-energy concentrates there, the boundary loops on short parameter intervals around the point sweep out all characteristic leaves except a set of arbitrarily small measure.
--
--   **Formalization Note** The convergence is `TendstoCInftyLocWithin u v (closedBall 0 1) ((ball (ccwLoop 1 t₀) r)ᶜ ∪ {ccwLoop 1 t₀})`; the $d\lambda$-energy is `dlambdaEnergy`, Hofer energy `energy H`. Lying on the same leaf is `SameLeaf e (c k t) (ccwLoop 1 (θ + s'))`. The disk data are `IsEmbeddedHoloDisk`, `HasDiskBoundary` and `SameLeaf` of `FiniteEnergyPlane_SpanningDisk`, exactly as in `FiniteEnergyPlane.exists_gradNorm_le_near_boundary`. The unit circle is parametrized as `ccwLoop 1 t` $=e^{2\pi i t}$, so $z^*$ is `ccwLoop 1 t₀`; $D\cap B_r(z^*)$ is `closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, Theorem 2.1

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Boundary loops converging near a point of energy concentration meet almost every leaf. Let `e` be a
special spanning disk and `K` a compact set of parameters in the closed unit disk not containing `z₀`.
Let `u k` be embedded `J̃`-holomorphic disks whose boundary loops `t ↦ e(c k t)` lie in `e(K)` and wind
once around `e z₀`. Let `z* = e^{2πi t₀}`, `γ > 0` and `0 < s < r`. Assume that `u k` converges in
`C^∞_loc` on the closed disk within distance `r` of `z*`, minus `z*`, up to the unit circle, to a map
`v` that is `J̃`-holomorphic with finite energy in the open disk there and maps the unit circle there
into `e(K)`; that `v` agrees off `z*` with a map `w` smooth on the closed disk within distance `s` of
`z*`; and that for every `δ > 0` the `dλ`-energy of `u k` on the open disk within distance `δ` of `z*`
eventually exceeds `γ`. Then for every `δ > 0`, eventually there is `θ` such that every circle point
`e^{2πi(θ + s')}` with `0 ≤ s' ≤ 1 - δ` lies on the leaf of some `c k t` with `|t - t₀| < δ`. -/
theorem eventually_sameLeaf_cover_of_tendsto_smooth_limit (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (t₀ γ : ℝ) (hγ : 0 < γ)
    (hconc : ∀ δ > 0, ∀ᶠ k in atTop,
      ENNReal.ofReal γ < dlambdaEnergy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) δ) (u k))
    (r : ℝ) (hr : 0 < r) (v : ℂ → V 1)
    (hv : ContDiffOn ℝ ∞ v ((closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}))
    (hv₀ : ∀ z ∈ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}, v z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v)
    (hE : energy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball (ccwLoop 1 t₀) r, z ≠ ccwLoop 1 t₀ → v z ∈ e '' K)
    (hlim : TendstoCInftyLocWithin u v (closedBall 0 1)
      ((ball (ccwLoop 1 t₀) r)ᶜ ∪ {ccwLoop 1 t₀}))
    (s : ℝ) (hs : 0 < s) (hsr : s < r) (w : ℂ → V 1)
    (hw : ContDiffOn ℝ ∞ w (closedBall 0 1 ∩ closedBall (ccwLoop 1 t₀) s))
    (hwv : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ closedBall (ccwLoop 1 t₀) s, z ≠ ccwLoop 1 t₀ → w z = v z) :
    ∀ δ > 0, ∀ᶠ k in atTop, ∃ θ : ℝ, ∀ s' ∈ Icc (0 : ℝ) (1 - δ),
      ∃ t ∈ Ioo (t₀ - δ) (t₀ + δ), SameLeaf e (c k t) (ccwLoop 1 (θ + s')) := by
  sorry

end FiniteEnergyPlane
