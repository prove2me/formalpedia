-- Prove2me | Theorems.hex_60.hex_a9.Thm_FiniteEnergyPlane_exists_isCompact_mapsTo_near_boundary_point_of_gradNorm_le
-- name    : FiniteEnergyPlane.exists_isCompact_mapsTo_near_boundary_point_of_gradNorm_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T10:24:43.38101+00:00
-- url     : https://prove2.me/theorems/60a9e5a5-c744-5345-9c14-45176c6bebef
-- title:
--   Images in a fixed compact set near a boundary point for maps with bounded gradients
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $J$ a smooth $d\lambda_0$-compatible complex structure on the contact planes $\xi$, and $\tilde J$ the induced almost complex structure on the symplectization $\mathbb{R}\times S\cong\mathbb{R}^4\setminus\{0\}$. Write $D$ for the closed unit disk and $\mathring D$ for the open one.
--
--   Let $z'\in\partial D$, $r>0$, and $W=(D\cap B_r(z'))\setminus\{z'\}$. Let $u_k:\mathbb{C}\to\mathbb{R}^4$ be $C^1$ and nonvanishing on $W$, mapping the points of the unit circle in $W$ into $S$. Assume that for every compact $Q\subseteq W$ there is $M$ with $|\nabla u_k(z)|\le M$ for all $k$ and all $z\in Q\cap\mathring D$.
--
--   Then for every compact $Q\subseteq W$ there is a compact set $K'\subset\mathbb{R}^4$ with $0\notin K'$ and $u_k(Q)\subseteq K'$ for all $k$.
--
--   Here $|\nabla u(z)|=\|D(a\circ u)(z)\|+\|D(\operatorname{pr}\circ u)(z)\|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$.
--
--   Role: a priori control of the values of a sequence of maps near a boundary point of the disk, from gradient bounds and the boundary condition alone; it supplies the "images in a fixed compact set" hypothesis of local compactness statements.
--
--   **Formalization Note** $|\nabla u|$ is `gradNorm H u`, $S$ is `energySurface H`, and $W$ is `(closedBall 0 1 ∩ ball z' r) \ {z'}`; $z'\in\partial D$ is `‖z'‖ = 1`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, Theorem 2.1

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Compact images near a boundary point of the unit disk. Let `S` be a strictly star-shaped level, `z' ∈ ∂D`
and `r > 0`, and put `W = (D ∩ B_r(z')) \ {z'}` with `D` the closed unit disk. Let `u k` be `C¹` and nonvanishing
on `W`, with the points of the unit circle in `W` mapped into `S`. Assume that on every compact subset of `W`
the gradient `|∇(u k)|` is bounded at the points of the open disk, uniformly in `k`. Then every compact subset
of `W` is mapped by all `u k` into one compact set not containing `0`. -/
theorem exists_isCompact_mapsTo_near_boundary_point_of_gradNorm_le (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (z' : ℂ) (hz' : ‖z'‖ = 1) (r : ℝ) (u : ℕ → ℂ → V 1)
    (hu : ∀ k, ContDiffOn ℝ 1 (u k) ((closedBall 0 1 ∩ ball z' r) \ {z'}))
    (hu₀ : ∀ k, ∀ z ∈ (closedBall 0 1 ∩ ball z' r) \ {z'}, u k z ≠ 0)
    (hb : ∀ k, ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball z' r, z ≠ z' → u k z ∈ energySurface H)
    (hgrad : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ (closedBall 0 1 ∩ ball z' r) \ {z'} →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Q ∩ ball (0 : ℂ) 1, gradNorm H (u k) z ≤ M) :
    ∀ Q : Set ℂ, IsCompact Q → Q ⊆ (closedBall 0 1 ∩ ball z' r) \ {z'} →
      ∃ K' : Set (V 1), IsCompact K' ∧ (0 : V 1) ∉ K' ∧ ∀ k, ∀ z ∈ Q, u k z ∈ K' := by
  sorry

end FiniteEnergyPlane
