-- Prove2me | Theorems.hex_5d.hex_01.Thm_FiniteEnergyPlane_exists_contDiffOn_closedBall_det_ne_zero_smul_boundary
-- name    : FiniteEnergyPlane.exists_contDiffOn_closedBall_det_ne_zero_smul_boundary
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T11:47:18.72656+00:00
-- url     : https://prove2.me/theorems/5d018d00-a7f1-5f88-b5c2-5f9558c65328
-- title:
--   Completing a nonvanishing field on the disk to a complex frame with prescribed boundary lines
-- statement:
--   Let $\tau:\mathbb{C}\to\mathbb{C}^2$ be smooth and nowhere zero on the closed unit disk $\bar D$, and let $w:\mathbb{R}\to\mathbb{C}^2$ be smooth and $1$-periodic such that, with $\det(a,b)=a_1b_2-a_2b_1$,
--   $$t\mapsto\det\big(\tau(e^{2\pi it}),w(t)\big)$$
--   is a loop in $\mathbb{C}\setminus\{0\}$ with winding number $0$. Then there is $\nu:\mathbb{C}\to\mathbb{C}^2$, smooth on $\bar D$, with $\det(\tau(z),\nu(z))\neq0$ for all $z\in\bar D$ and $\nu(e^{2\pi it})\in\mathbb{R}\,w(t)$ for all $t$.
--
--   Role: a complex frame $(\tau,\nu)$ of the trivial bundle $\bar D\times\mathbb{C}^2$ whose second vector lies on prescribed real lines along the boundary; the vanishing winding number is exactly the obstruction.
--
--   **Formalization Note** $\mathbb{C}^2$ is `ℂ × ℂ`, smooth on $\bar D$ is `ContDiffOn ℝ ∞ · (closedBall 0 1)`, $e^{2\pi it}$ is `ccwLoop 1 t`, $w$ smooth is `ContDiff ℝ ∞ w`, and $\nu(e^{2\pi it})\in\mathbb{R}\,w(t)$ is `∃ r : ℝ, ν (ccwLoop 1 t) = r • w t`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3, Theorem 17

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Let `τ` be smooth and nowhere zero on the closed unit disk with values in `ℂ²`, and `w` a smooth
`1`-periodic loop in `ℂ²` such that `t ↦ det(τ(e^{2πit}), w(t))` has winding number `0`. Then there is
`ν`, smooth on the closed disk, with `det(τ z, ν z) ≠ 0` on the closed disk and `ν(e^{2πit})` a real
multiple of `w(t)` for every `t`. Here `det(a, b) = a₁ b₂ - a₂ b₁`. -/
theorem exists_contDiffOn_closedBall_det_ne_zero_smul_boundary (τ : ℂ → ℂ × ℂ)
    (hτ : ContDiffOn ℝ ∞ τ (closedBall 0 1)) (hτ0 : ∀ z ∈ closedBall (0 : ℂ) 1, τ z ≠ 0)
    (w : ℝ → ℂ × ℂ) (hw : ContDiff ℝ ∞ w) (hwp : Function.Periodic w 1)
    (hwind : HasLoopWind
      (fun t => (τ (ccwLoop 1 t)).1 * (w t).2 - (τ (ccwLoop 1 t)).2 * (w t).1) 0) :
    ∃ ν : ℂ → ℂ × ℂ, ContDiffOn ℝ ∞ ν (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (τ z).1 * (ν z).2 - (τ z).2 * (ν z).1 ≠ 0) ∧
      ∀ t : ℝ, ∃ r : ℝ, ν (ccwLoop 1 t) = r • w t := by
  sorry

end FiniteEnergyPlane
