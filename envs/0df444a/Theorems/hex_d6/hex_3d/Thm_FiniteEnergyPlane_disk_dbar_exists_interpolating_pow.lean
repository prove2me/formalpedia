-- Prove2me | Theorems.hex_d6.hex_3d.Thm_FiniteEnergyPlane_disk_dbar_exists_interpolating_pow
-- name    : FiniteEnergyPlane.disk_dbar_exists_interpolating_pow
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-28T10:21:09.977858+00:00
-- url     : https://prove2.me/theorems/d63d024e-745d-5ba3-9337-16205e4fe683
-- title:
--   Solvability of $\bar\partial w=f$ on the disk with $w(\zeta)\in\mathbb{R}\,\zeta^k$ on the circle and prescribed values at $k$ interior points and at $1$
-- statement:
--   Let $D$ be the closed unit disk and $k\ge0$. Let $f$ be smooth on $D$, let $z_1,\dots,z_k$ be distinct points of the open disk, let $c_1,\dots,c_k\in\mathbb{C}$ and $r\in\mathbb{R}$. Then there is a smooth $w:D\to\mathbb{C}$ with
--   $$\partial_sw+i\,\partial_tw=f\ \text{ in the interior},\qquad w(\zeta)\in\mathbb{R}\,\zeta^k\ \text{ for } |\zeta|=1,$$
--   $$w(z_j)=c_j\quad(j=1,\dots,k),\qquad w(1)=r .$$
--
--   Role: the model case ($A=0$, boundary loop $\zeta\mapsto\mathbb{R}\,\zeta^k$) of the solvability of the linear Cauchy–Riemann problem on the disk with a loop of real lines as boundary condition, including interpolation at $k$ interior points and one boundary point.
--
--   **Formalization Note** Smoothness on $D$ is `ContDiffOn` on the closed ball, $\partial_s,\partial_t$ are `ds`, `dt`, the boundary condition is required at every point of `sphere 0 1`, and the points are an injective `z : Fin k → ℂ` into the open ball.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorems 12 and 15 (ingredient of the solvability statement)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- For `k ≥ 0`, every smooth `f` on the closed unit disk `D`, `k` distinct points `z₁, …, z_k` of
the open disk, values `c₁, …, c_k ∈ ℂ` and `r ∈ ℝ`, there is a smooth `w` on `D` with
`∂ₛw + i ∂ₜw = f` in the open disk, `w(ζ) ∈ ℝ ζ^k` for `|ζ| = 1`, `w(z_j) = c_j` and `w(1) = r`. -/
theorem disk_dbar_exists_interpolating_pow (k : ℕ) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) (z : Fin k → ℂ) (hz : Function.Injective z)
    (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1) (c : Fin k → ℂ) (r : ℝ) :
    ∃ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (closedBall 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ds w ζ + Complex.I * dt w ζ = f ζ) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, ∃ s : ℝ, w ζ = s • ζ ^ k) ∧
      (∀ j, w (z j) = c j) ∧ w 1 = r := by
  sorry

end FiniteEnergyPlane
