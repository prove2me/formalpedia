-- Prove2me | Theorems.hex_9c.hex_3b.Thm_FiniteEnergyPlane_exists_isCompatibleXiStructure_piXi_ds_eq
-- name    : FiniteEnergyPlane.exists_isCompatibleXiStructure_piXi_ds_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T21:36:04.587876+00:00
-- url     : https://prove2.me/theorems/9c3ba2a1-36b5-5491-8105-30298b6c1e6f
-- title:
--   A compatible complex structure on the contact planes adapted to a dλ-positive disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact form $\lambda=\lambda_0|_S$, Reeb field $R$ and contact planes $\xi$, and let $\pi_\xi v=v-\lambda(v)R$ be the projection onto $\xi$ along $R$. Let $R_0>1$ and let $w:\mathbb{C}\to\mathbb{R}^4$ be a smooth map which is injective on the disk $\{|z|<R_0\}$, takes values in $S$ there, and satisfies
--   $$d\lambda(w_s,w_t)>0\qquad\text{on }\{|z|<R_0\}.$$
--   Then there is a smooth $d\lambda$-compatible complex structure $J_0$ on $\xi$ with
--   $$J_0(w(z))\,\pi_\xi w_s(z)=\pi_\xi w_t(z)\qquad\text{for all }|z|\le 1 .$$
--
--   So the restriction of $w$ to the closed unit disk is the projection to $S$ of a $\tilde J_0$-holomorphic disk for a suitable compatible $J_0$, as soon as its $\mathbb{R}$-coordinate solves the remaining Cauchy–Riemann equations.
--
--   **Formalization Note** The level is `IsStrictlyStarShapedLevel H` in `V 1`; $d\lambda(w_s,w_t)$ is `omega0 (ds w z) (dt w z)`; compatible structures are `IsCompatibleXiStructure H J₀` (smooth on all of `V 1`, conditions on `S` and `ξ`); $\pi_\xi$ is `piXi H (w z)`, as in `FiniteEnergyPlane_Setting` and `FiniteEnergyPlane_Winding`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- A compatible complex structure on `ξ` adapted to a disk on which `dλ` is positive. Let `w`
be a smooth map, injective on the disk of radius `R > 1`, with values in `S` there, such that
`dλ(∂ₛw, ∂ₜw) > 0` on that disk. Then some smooth compatible `J₀` maps `π_ξ ∂ₛw` to
`π_ξ ∂ₜw` at every point of the closed unit disk. -/
theorem exists_isCompatibleXiStructure_piXi_ds_eq (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (w : ℂ → V 1) (R : ℝ) (hR : 1 < R)
    (hw : ContDiff ℝ ∞ w) (hS : Set.MapsTo w (ball 0 R) (energySurface H))
    (hinj : Set.InjOn w (ball 0 R))
    (hpos : ∀ z ∈ ball (0 : ℂ) R, 0 < omega0 (ds w z) (dt w z)) :
    ∃ J₀ : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J₀ ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, J₀ (w z) (piXi H (w z) (ds w z)) = piXi H (w z) (dt w z) := by
  sorry

end FiniteEnergyPlane
