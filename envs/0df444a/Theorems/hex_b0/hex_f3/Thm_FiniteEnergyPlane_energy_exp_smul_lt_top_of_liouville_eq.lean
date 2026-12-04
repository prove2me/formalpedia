-- Prove2me | Theorems.hex_b0.hex_f3.Thm_FiniteEnergyPlane_energy_exp_smul_lt_top_of_liouville_eq
-- name    : FiniteEnergyPlane.energy_exp_smul_lt_top_of_liouville_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T21:36:03.679248+00:00
-- url     : https://prove2.me/theorems/b0f3d4b7-a04c-551f-a157-93737fc93c79
-- title:
--   Finite energy of the radial lift of a disk with rotationally symmetric Liouville pullback
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level with contact form $\lambda=\lambda_0|_S$, and let $E$ denote Hofer's energy of maps into the symplectization $\mathbb{R}^{2n+2}\setminus\{0\}\cong\mathbb{R}\times S$. Let $R>1$, $K>0$, and let $w$ be a $C^1$ map on the disk $\{|z|<R\}$ with values in $S$ such that, with $z=s+it$,
--   $$w^*\lambda=K\,(s\,dt-t\,ds)\qquad\text{on }\{|z|<R\}.$$
--   Then the map $z\mapsto e^{K(|z|^2-1)}\,w(z)$ has finite energy on the open unit disk.
--
--   This is the energy bound needed for explicit disks in the symplectization whose projection to $S$ has rotationally symmetric Liouville pullback, such as disks built over a radial patch of a characteristic foliation.
--
--   **Formalization Note** The level is `IsStrictlyStarShapedLevel H` in `V n`; $w^*\lambda=K(s\,dt-t\,ds)$ is stated as `liouville (w z) (ds w z) = -(K * z.im)` and `liouville (w z) (dt w z) = K * z.re` on `ball 0 R`; the energy is `energy H (ball 0 1)`, as in `FiniteEnergyPlane_Setting`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric

/-- Finite energy of the radial lift of a disk with rotationally symmetric Liouville pullback. Let
`w` be `C¹` on the disk of radius `R > 1` with values in `S`, and suppose
`w*λ = K (s dt - t ds)` there, `K > 0`. Then the lift `z ↦ e^{K(|z|² - 1)} w(z)` has finite
Hofer energy on the open unit disk. -/
theorem energy_exp_smul_lt_top_of_liouville_eq {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (w : ℂ → V n) (R K : ℝ) (hR : 1 < R) (hK : 0 < K)
    (hw : ContDiffOn ℝ 1 w (ball 0 R)) (hS : Set.MapsTo w (ball 0 R) (energySurface H))
    (hls : ∀ z ∈ ball (0 : ℂ) R, liouville (w z) (ds w z) = -(K * z.im))
    (hlt : ∀ z ∈ ball (0 : ℂ) R, liouville (w z) (dt w z) = K * z.re) :
    energy H (ball 0 1) (fun z => Real.exp (K * (‖z‖ ^ 2 - 1)) • w z) < ⊤ := by
  sorry

end FiniteEnergyPlane
