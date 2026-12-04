-- Prove2me | Theorems.hex_5a.hex_e9.Thm_FiniteEnergyPlane_exists_tendsto_boundary_puncture
-- name    : FiniteEnergyPlane.exists_tendsto_boundary_puncture
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T11:41:41.468379+00:00
-- url     : https://prove2.me/theorems/5ae9e81b-53c4-5814-b047-163e5049e7ba
-- title:
--   A finite-energy pseudoholomorphic disk with a gradient bound has a limit in e(K) at a boundary puncture
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, with associated almost complex structure $\tilde J$ on $\mathbb{R}^4\setminus\{0\}$. Let $e$ embed the disk of radius $\rho>1$ into $S$, and let $K\subset B_\rho$ be a compact set of parameters on which the characteristic field of $e$ has no zero. $D$ is the closed unit disk and $\mathring D$ the open one.
--
--   Let $u:D\setminus\{1\}\to\mathbb{R}^4\setminus\{0\}$ be smooth, $\tilde J$-holomorphic on $\mathring D$, with
--   $$E(u)<\infty,\qquad u(z)\in e(K)\ \text{ for }|z|=1,\ z\ne1 .$$
--   For interior points we write $|\nabla u(z)|=|D(a\circ u)(z)|+|D(\operatorname{pr}\circ u)(z)|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$. Assume there are $r>0$ and $C$ with $|z-1|\,|\nabla u(z)|\le C$ for all $z\in\mathring D$ with $|z-1|<r$. Then there is $x_0\in e(K)$ with
--   $$u(z)\to x_0\qquad(z\to1,\ z\in D\setminus\{1\}).$$
--
--   Role: continuity of $u$ at the boundary puncture, the second step towards Hofer's Theorem 32.
--
--   **Formalization Note** The limit is `Tendsto u (𝓝[closedBall 0 1 \ {1}] 1) (𝓝 x₀)`; $|\nabla u|$ is `gradNorm H u`; $E(u)$ is Hofer's energy on the open disk.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorem 32

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Limit at a boundary puncture. Under the hypotheses of Hofer (1993), Theorem 32, together with the bound
`|z - 1| · |∇u(z)| ≤ C` for interior points `z` near `1`, the map `u` has a limit `x₀ ∈ e(K)` as `z → 1`
within the closed unit disk. -/
theorem exists_tendsto_boundary_puncture (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (u : ℂ → V 1) (hu : ContDiffOn ℝ ∞ u (closedBall 0 1 \ {1}))
    (hu₀ : ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hE : energy H (ball 0 1) u < ⊤) (hb : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → u z ∈ e '' K)
    (hG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      ‖z - 1‖ * gradNorm H u z ≤ C) :
    ∃ x₀ ∈ e '' K, Tendsto u (𝓝[closedBall 0 1 \ {1}] 1) (𝓝 x₀) := by
  sorry

end FiniteEnergyPlane
