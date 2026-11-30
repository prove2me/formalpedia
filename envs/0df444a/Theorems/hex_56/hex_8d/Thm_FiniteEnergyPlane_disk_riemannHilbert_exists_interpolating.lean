-- Prove2me | Theorems.hex_56.hex_8d.Thm_FiniteEnergyPlane_disk_riemannHilbert_exists_interpolating
-- name    : FiniteEnergyPlane.disk_riemannHilbert_exists_interpolating
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T13:14:00.500328+00:00
-- url     : https://prove2.me/theorems/568d0acc-018b-5124-8a04-103954832911
-- title:
--   Solvability of the disk boundary value problem with prescribed values at $k$ interior points and one boundary point
-- statement:
--   Let $D$ be the closed unit disk, $A$ a smooth map from $D$ to the real-linear endomorphisms of $\mathbb{C}$, and $\varphi:\mathbb{R}\to\mathbb{C}\setminus\{0\}$ a smooth $1$-periodic loop of winding number $k\ge0$. For $f:D\to\mathbb{C}$, a solution for $f$ is a smooth $w:D\to\mathbb{C}$ with
--   $$\partial_sw+i\,\partial_tw+A\,w=f\ \text{ in the interior},\qquad w(e^{2\pi it})\in\mathbb{R}\,\varphi(t)\ \text{ for all }t .$$
--   Let $f$ be smooth on $D$, let $z_1,\dots,z_k$ be distinct points of the open disk, let $c_1,\dots,c_k\in\mathbb{C}$ and $r\in\mathbb{R}$. Then there is a solution $w$ for $f$ with
--   $$w(z_j)=c_j\quad(j=1,\dots,k),\qquad w(1)=r\,\varphi(0).$$
--
--   Role: the problem is solvable for every right-hand side, and the homogeneous solutions realize all values at $k$ interior points and the real coordinate at one boundary point, so the space of homogeneous solutions has dimension at least $2k+1$.
--
--   **Formalization Note** Smoothness on $D$ is `ContDiffOn` on the closed ball, the winding number is `HasLoopWind`, the points are an injective `z : Fin k → ℂ` into the open ball, and the boundary point $1$ is `ccwLoop 1 0`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorems 12 and 15

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `φ` be a smooth loop in `ℂ \ {0}` with winding number `k ≥ 0` and `A` a smooth real-linear
zeroth-order term on the closed unit disk `D`. For every smooth `f` on `D`, every `k` distinct
points `z₁, …, z_k` of the open disk, all values `c₁, …, c_k ∈ ℂ` and every `r ∈ ℝ`, there is a
smooth solution `w` on `D` of `∂ₛw + i ∂ₜw + A w = f` with `w(e^{2πit}) ∈ ℝ φ(t)` such that
`w(z_j) = c_j` for all `j` and `w(1) = r φ(0)`. -/
theorem disk_riemannHilbert_exists_interpolating (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) (f : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1))
    (z : Fin k → ℂ) (hz : Function.Injective z) (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1)
    (c : Fin k → ℂ) (r : ℝ) :
    ∃ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (closedBall 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ds w ζ + Complex.I * dt w ζ + A ζ (w ζ) = f ζ) ∧
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • φ t) ∧
      (∀ j, w (z j) = c j) ∧ w (ccwLoop 1 0) = r • φ 0 := by
  sorry

end FiniteEnergyPlane
