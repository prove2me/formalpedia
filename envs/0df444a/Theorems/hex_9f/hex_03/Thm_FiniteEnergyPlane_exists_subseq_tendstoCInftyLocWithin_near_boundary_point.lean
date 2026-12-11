-- Prove2me | Theorems.hex_9f.hex_03.Thm_FiniteEnergyPlane_exists_subseq_tendstoCInftyLocWithin_near_boundary_point
-- name    : FiniteEnergyPlane.exists_subseq_tendstoCInftyLocWithin_near_boundary_point
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T10:04:45.439877+00:00
-- url     : https://prove2.me/theorems/9f03363e-7fd2-54af-9b71-624484a9db47
-- title:
--   Local limits of pseudoholomorphic disks near a boundary point with bounded gradients
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ and contact planes $\xi$, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J$ the induced almost complex structure on the symplectization $\mathbb{R}\times S\cong\mathbb{R}^4\setminus\{0\}$. Let $P=(x,T)$ be a periodic Reeb orbit and $e$ a special spanning disk for $P$ with singular point $e(z_0)$. Let $K\subset D\setminus\{z_0\}$ be compact. Here $D$ is the closed unit disk and $\mathring D$ the open one.
--
--   Let $(u_k)$ be embedded $\tilde J$-holomorphic disks whose boundary loops $t\mapsto e(c_k(t))$ lie in $e(K)$ and have winding number $1$ around $e(z_0)$. Let $z^*=e^{2\pi i t_0}$ and $r>0$, and assume that for every compact $K'\subset (D\cap B_r(z^*))\setminus\{z^*\}$ there is $M$ with $|\nabla u_k(z)|\le M$ for all $k$ and all $z\in K'\cap\mathring D$.
--
--   Then there are a subsequence $u_{\varphi(j)}$ and a map $v$ on $(D\cap B_r(z^*))\setminus\{z^*\}$ that is smooth and nonvanishing there, $\tilde J$-holomorphic on $\mathring D\cap B_r(z^*)$ with finite Hofer energy $E(v;\mathring D\cap B_r(z^*))<\infty$, and maps $(\partial D\cap B_r(z^*))\setminus\{z^*\}$ into $e(K)$, such that $u_{\varphi(j)}\to v$ in $C^\infty_{loc}$ on $(D\cap B_r(z^*))\setminus\{z^*\}$ up to the unit circle: for every compact $K'$ in that set and every $m$, the $m$-th derivatives within $D$ converge uniformly on $K'$.
--
--   Here $|\nabla u(z)|=\|D(a\circ u)(z)\|+\|D(\operatorname{pr}\circ u)(z)\|$ at interior points, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$; the $d\lambda$-energy of $u$ on $U$ is $\int_U u^*d\lambda$.
--
--   Role: a local compactness statement for sequences of disks with boundary on a spanning disk, near a boundary point around which the gradients stay bounded (the point itself excluded); the limit keeps the boundary condition and has finite energy.
--
--   **Formalization Note** $|\nabla u|$ is `gradNorm`, used at points of the open disk only; Hofer energy is `energy H`. The convergence is `TendstoCInftyLocWithin (fun k => u (φ k)) v (closedBall 0 1) ((ball (ccwLoop 1 t₀) r)ᶜ ∪ {ccwLoop 1 t₀})`. The disk data are `IsEmbeddedHoloDisk`, `HasDiskBoundary` and `SameLeaf` of `FiniteEnergyPlane_SpanningDisk`, exactly as in `FiniteEnergyPlane.exists_gradNorm_le_near_boundary`. The unit circle is parametrized as `ccwLoop 1 t` $=e^{2\pi i t}$, so $z^*$ is `ccwLoop 1 t₀`; $D\cap B_r(z^*)$ is `closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, Theorem 2.1

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A local limit of pseudoholomorphic disks near a boundary point. Let `e` be a special spanning disk
and `K` a compact set of parameters in the closed unit disk not containing `z₀`. Let `u k` be embedded
`J̃`-holomorphic disks whose boundary loops `t ↦ e(c k t)` lie in `e(K)` and wind once around `e z₀`.
Let `z* = e^{2πi t₀}` and `r > 0`, and assume that on every compact subset of the closed disk within
distance `r` of `z*`, minus `z*`, `|∇(u k)|` is bounded at the points of the open disk uniformly in `k`.
Then a subsequence converges in `C^∞_loc` on that set, up to the unit circle, to a map `v` that is
smooth and nonvanishing there, `J̃`-holomorphic with finite energy in the open disk within distance `r`
of `z*`, and maps the unit circle within distance `r` of `z*`, minus `z*`, into `e(K)`. -/
theorem exists_subseq_tendstoCInftyLocWithin_near_boundary_point (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (t₀ r : ℝ) (hr : 0 < r)
    (hbd : ∀ Kc : Set ℂ, IsCompact Kc →
      Kc ⊆ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀} →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Kc ∩ ball (0 : ℂ) 1, gradNorm H (u k) z ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℂ → V 1,
      ContDiffOn ℝ ∞ v ((closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}) ∧
      (∀ z ∈ (closedBall 0 1 ∩ ball (ccwLoop 1 t₀) r) \ {ccwLoop 1 t₀}, v z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v ∧
      energy H (ball 0 1 ∩ ball (ccwLoop 1 t₀) r) v < ⊤ ∧
      (∀ z ∈ sphere (0 : ℂ) 1 ∩ ball (ccwLoop 1 t₀) r, z ≠ ccwLoop 1 t₀ → v z ∈ e '' K) ∧
      TendstoCInftyLocWithin (fun k => u (φ k)) v (closedBall 0 1)
        ((ball (ccwLoop 1 t₀) r)ᶜ ∪ {ccwLoop 1 t₀}) := by
  sorry

end FiniteEnergyPlane
