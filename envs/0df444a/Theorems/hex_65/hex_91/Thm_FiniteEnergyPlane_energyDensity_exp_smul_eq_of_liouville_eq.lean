-- Prove2me | Theorems.hex_65.hex_91.Thm_FiniteEnergyPlane_energyDensity_exp_smul_eq_of_liouville_eq
-- name    : FiniteEnergyPlane.energyDensity_exp_smul_eq_of_liouville_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T22:21:54.516628+00:00
-- url     : https://prove2.me/theorems/65914a02-ee74-5d82-8dcd-a166bd017ad3
-- title:
--   Energy density of the radial lift of a disk with rotationally symmetric Liouville pullback
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level with contact form $\lambda=\lambda_0|_S$, and write points of the symplectization $\mathbb{R}^{2n+2}\setminus\{0\}\cong\mathbb{R}\times S$ as $y=e^{2a}x$ with $x\in S$. Let $R,K\in\mathbb{R}$ and let $w$ map the disk $\{|z|<R\}$ into $S$ with, for $z=s+it$,
--   $$\lambda(\partial_s w)=-Kt,\qquad \lambda(\partial_t w)=Ks\qquad\text{on }\{|z|<R\}.$$
--   Put $u(z)=e^{K(|z|^2-1)}\,w(z)$. Then for every function $\varphi:\mathbb{R}\to\mathbb{R}$ and every $|z|<R$, the integrand of $u^*d(\varphi(a)\lambda)$ with respect to $ds\wedge dt$ equals
--   $$\varphi'\!\Big(\tfrac{K(|z|^2-1)}{2}\Big)\,K^2|z|^2+\varphi\Big(\tfrac{K(|z|^2-1)}{2}\Big)\,\omega_0(\partial_s w,\partial_t w).$$
--
--   This identifies the Hofer energy density of explicit radial lifts of disks in $S$, the input for bounding their energy.
--
--   **Formalization Note** The level is `IsStrictlyStarShapedLevel H` in `V n`; the density is `energyDensity H φ u z` from `FiniteEnergyPlane_Setting`, and the hypotheses on $w$ are `liouville (w z) (ds w z) = -(K * z.im)` and `liouville (w z) (dt w z) = K * z.re` on `ball 0 R`. No regularity of $w$ is assumed; derivatives are Fréchet derivatives (`fderiv`), which are zero where $w$ is not differentiable, and the identity holds as stated.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric

/-- Energy density of the radial lift of a map into `S` with rotationally symmetric Liouville
pullback. Let `w` take values in `S` on the disk of radius `R`, with
`w*λ = K (s dt - t ds)` there. Then at every point `z` of that disk, for every `φ`, the energy
density of `u(z) = e^{K(|z|² - 1)} w(z)` is
`φ'(K(|z|² - 1)/2) K² |z|² + φ(K(|z|² - 1)/2) ω₀(∂ₛw, ∂ₜw)`. -/
theorem energyDensity_exp_smul_eq_of_liouville_eq {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (w : ℂ → V n) (R K : ℝ)
    (hS : Set.MapsTo w (ball 0 R) (energySurface H))
    (hls : ∀ z ∈ ball (0 : ℂ) R, liouville (w z) (ds w z) = -(K * z.im))
    (hlt : ∀ z ∈ ball (0 : ℂ) R, liouville (w z) (dt w z) = K * z.re)
    (φ : ℝ → ℝ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
    energyDensity H φ (fun z => Real.exp (K * (‖z‖ ^ 2 - 1)) • w z) z =
      deriv φ (K * (‖z‖ ^ 2 - 1) / 2) * (K ^ 2 * ‖z‖ ^ 2) +
        φ (K * (‖z‖ ^ 2 - 1) / 2) * omega0 (ds w z) (dt w z) := by
  sorry

end FiniteEnergyPlane
