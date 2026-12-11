-- Prove2me | Theorems.hex_49.hex_36.Thm_FiniteEnergyPlane_false_of_blowup_near_boundary_at_interior_scale
-- name    : FiniteEnergyPlane.false_of_blowup_near_boundary_at_interior_scale
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T19:55:27.325695+00:00
-- url     : https://prove2.me/theorems/49367b17-5f4a-55e6-ac1c-baecae51fd53
-- title:
--   Normalized pseudoholomorphic disks admit no gradient blow-up near the boundary at the interior scale
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ and contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$. Let $P=(x,T)$ be a periodic Reeb orbit and $e$ a special spanning disk for $P$ with singular point $e(z_0)$. Let $K\subset D\setminus\{z_0\}$ be compact and let $q_1,q_2,q_3$ be distinct points of the unit circle. Here $D$ is the closed unit disk and $\mathring D$ the open one.
--
--   Let $(u_k)$ be embedded $\tilde J$-holomorphic disks whose boundary loops $t\mapsto e(c_k(t))$ lie in $e(K)$, have winding number $1$ around $e(z_0)$, and have $c_k(0),c_k(\tfrac14),c_k(\tfrac12)$ on the characteristic leaves through $q_1,q_2,q_3$.
--
--   Let $\zeta_k\in D$, $R_k\in\mathbb{R}$, $\varepsilon_k>0$ and $p_k\in\mathring D$ satisfy
--   $$\varepsilon_k\to0,\qquad \varepsilon_kR_k\to\infty,\qquad |\nabla u_k(y)|\le 2R_k\ \text{ for } y\in\mathring D,\ |y-\zeta_k|\le\varepsilon_k,$$
--   $$|p_k-\zeta_k|\,R_k\le1,\qquad R_k\le 2\,|\nabla u_k(p_k)| .$$
--   If $|\zeta_k|\to1$, then $(1-|\zeta_k|)\,R_k$ does not tend to $+\infty$.
--
--   Here $|\nabla u(z)|=\|D(a\circ u)(z)\|+\|D(\operatorname{pr}\circ u)(z)\|$ at interior points, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$.
--
--   Role: a uniform statement about normalized families of disks: points where the gradient is large and almost maximal cannot approach the boundary while staying many inverse gradients away from it.
--
--   **Formalization Note** $|\nabla u|$ is `gradNorm`, used at points of the open disk only. The disk data are `IsEmbeddedHoloDisk`, `HasDiskBoundary` and `SameLeaf` of `FiniteEnergyPlane_SpanningDisk`, exactly as in `FiniteEnergyPlane.exists_gradNorm_le_near_boundary`; the point $\zeta_k$ may lie on the unit circle. The conclusion is `False` under the extra hypotheses `Tendsto (fun k => ‖ζ k‖) atTop (𝓝 1)` and `Tendsto (fun k => (1 - ‖ζ k‖) * R k) atTop atTop`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, Theorem 2.1

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `e` be a special spanning disk, `K` a compact set of parameters in the closed unit disk not
containing `z₀`, and `q₁, q₂, q₃` three distinct points of the unit circle. Let `u k` be embedded
`J̃`-holomorphic disks whose boundary loops `t ↦ e(c k t)` lie in `e(K)`, wind once around `e z₀`, and meet
the characteristic leaves through `q₁, q₂, q₃` at `1, i, -1`. There are no points `ζ k` of the closed unit
disk with `|ζ k| → 1` and numbers `R k`, `ε k > 0` with `ε k → 0`, `ε k * R k → ∞`, `|∇(u k)| ≤ 2 R k` on the
open disk within distance `ε k` of `ζ k`, `|∇(u k)(p k)| ≥ R k / 2` at interior points `p k` with
`|p k - ζ k| * R k ≤ 1`, and `(1 - |ζ k|) * R k → ∞`. -/
theorem false_of_blowup_near_boundary_at_interior_scale (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (hc₁ : ∀ k, SameLeaf e (c k 0) q₁)
    (hc₂ : ∀ k, SameLeaf e (c k (1 / 4)) q₂) (hc₃ : ∀ k, SameLeaf e (c k (1 / 2)) q₃)
    (ζ : ℕ → ℂ) (hζ : ∀ k, ζ k ∈ closedBall (0 : ℂ) 1)
    (hζ1 : Tendsto (fun k => ‖ζ k‖) atTop (𝓝 1)) (R ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hεR : Tendsto (fun k => ε k * R k) atTop atTop)
    (hloc : ∀ k, ∀ y ∈ ball (0 : ℂ) 1, ‖y - ζ k‖ ≤ ε k → gradNorm H (u k) y ≤ 2 * R k)
    (p : ℕ → ℂ) (hp : ∀ k, p k ∈ ball (0 : ℂ) 1 ∧ ‖p k - ζ k‖ * R k ≤ 1)
    (hpR : ∀ k, R k ≤ 2 * gradNorm H (u k) (p k))
    (hint : Tendsto (fun k => (1 - ‖ζ k‖) * R k) atTop atTop) : False := by
  sorry

end FiniteEnergyPlane
