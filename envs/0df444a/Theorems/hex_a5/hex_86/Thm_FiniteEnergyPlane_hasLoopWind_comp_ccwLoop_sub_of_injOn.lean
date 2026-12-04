-- Prove2me | Theorems.hex_a5.hex_86.Thm_FiniteEnergyPlane_hasLoopWind_comp_ccwLoop_sub_of_injOn
-- name    : FiniteEnergyPlane.hasLoopWind_comp_ccwLoop_sub_of_injOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T21:36:04.716459+00:00
-- url     : https://prove2.me/theorems/a5860178-6cb1-51cb-a80c-b63b88e40e0e
-- title:
--   Image circles of an orientation-preserving injective chart wind once around the centre
-- statement:
--   Let $\varphi:\mathbb{C}\to\mathbb{C}$ be a $C^1$ map which is injective on the disk $\{|\zeta|<r\}$ and has positive Jacobian at $0$. Then for every $0<\tau<r$ the loop
--   $$t\longmapsto\varphi\big(\tau e^{2\pi i t}\big)-\varphi(0),\qquad t\in\mathbb{R},$$
--   has winding number $1$ around $0$.
--
--   This identifies the winding of image circles under an orientation-preserving injective chart, as needed for boundary loops of disks constructed in such a chart.
--
--   **Formalization Note** The Jacobian is `LinearMap.det` of `fderiv ℝ φ 0`; the circle is `ccwLoop τ`, and winding numbers of $1$-periodic loops are `HasLoopWind`, as in `FiniteEnergyPlane_Setting` and `FiniteEnergyPlane_Winding`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric

/-- Circles around the centre of an orientation-preserving injective chart wind once. Let
`φ : ℂ → ℂ` be `C¹`, injective on the disk of radius `r`, with positive Jacobian at `0`. Then for
every `0 < τ < r` the loop `t ↦ φ(τ e^{2πit}) - φ(0)` has winding number `1`. -/
theorem hasLoopWind_comp_ccwLoop_sub_of_injOn (φ : ℂ → ℂ) (r : ℝ) (hφ : ContDiff ℝ 1 φ)
    (hφi : Set.InjOn φ (ball 0 r))
    (hφd : 0 < LinearMap.det (fderiv ℝ φ 0 : ℂ →ₗ[ℝ] ℂ)) (τ : ℝ) (hτ : 0 < τ) (hτr : τ < r) :
    HasLoopWind (fun t => φ (ccwLoop τ t) - φ 0) 1 := by
  sorry

end FiniteEnergyPlane
