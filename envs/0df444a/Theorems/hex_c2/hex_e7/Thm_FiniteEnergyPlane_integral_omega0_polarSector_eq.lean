-- Prove2me | Theorems.hex_c2.hex_e7.Thm_FiniteEnergyPlane_integral_omega0_polarSector_eq
-- name    : FiniteEnergyPlane.integral_omega0_polarSector_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T10:37:42.10885+00:00
-- url     : https://prove2.me/theorems/c2e7e27c-a32a-5b2a-97e2-47adcd3edc86
-- title:
--   Stokes formula for the standard symplectic form on a polar sector of the unit disk
-- statement:
--   Let $W:\mathbb{C}\to\mathbb{R}^{2n+2}$ be of class $C^2$ on the closed unit disk $D$ (derivatives at boundary points taken within $D$). Write $\omega_0$ for the standard symplectic form and $\lambda_0=\tfrac12\,\omega_0(x,\cdot)$ for the Liouville form on $\mathbb{R}^{2n+2}$. Let $0<r_1<1$ and $\theta_1<\theta_2\le\theta_1+1$, and let
--   $$A=\{\rho e^{2\pi i\theta}\;:\;r_1<\rho<1,\ \theta_1<\theta<\theta_2\}$$
--   be the polar sector of $D$ that touches the unit circle along the arc $\{e^{2\pi i\theta}:\theta_1\le\theta\le\theta_2\}$.
--
--   Then
--   $$\int_A \omega_0(\partial_s W,\partial_t W)\,ds\,dt=\int_{\theta_1}^{\theta_2}\lambda_0\big(\tfrac{d}{d\theta}W(e^{2\pi i\theta})\big)d\theta-\int_{\theta_1}^{\theta_2}\lambda_0\big(\tfrac{d}{d\theta}W(r_1e^{2\pi i\theta})\big)d\theta-\int_{r_1}^{1}\lambda_0\big(\tfrac{d}{d\rho}W(\rho e^{2\pi i\theta_2})\big)d\rho+\int_{r_1}^{1}\lambda_0\big(\tfrac{d}{d\rho}W(\rho e^{2\pi i\theta_1})\big)d\rho,$$
--   where $\lambda_0$ is evaluated at the corresponding point $W(\cdot)$. That is, the integral of $W^*\omega_0=W^*d\lambda_0$ over $A$ equals the integral of $W^*\lambda_0$ over the positively oriented boundary of $A$.
--
--   This is the form of Stokes' theorem used for maps that are only smooth up to the unit circle, such as pseudoholomorphic disks with boundary on a surface: it relates their $d\lambda$-energy near a boundary point to the action of the boundary loop.
--
--   **Formalization Note.** The map is `W : ℂ → V n` with `ContDiffOn ℝ 2 W (closedBall 0 1)`; the integrand is `omega0 (ds W z) (dt W z)` and the sector is the image of `Ioo r₁ 1 ×ˢ Ioo θ₁ θ₂` under `(ρ, θ) ↦ ccwLoop ρ θ` $=\rho e^{2\pi i\theta}$. Boundary terms use `liouville (W p) (deriv … )`; the value of `deriv` at the endpoint $\rho=1$ of the radial sides does not affect the integrals.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, proof of Theorem 2.1 (pp. 179–181)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Set
open scoped ContDiff Real

/-- Stokes' formula for `ω₀` on a polar sector of the unit disk touching the unit circle. Let `W : ℂ → V n`
be `C²` on the closed unit disk, `0 < r₁ < 1` and `θ₁ < θ₂ ≤ θ₁ + 1`. The integral of `W*ω₀ =
ω₀(∂ₛW, ∂ₜW) ds dt` over the sector `{ρ e^{2πiθ} : r₁ < ρ < 1, θ₁ < θ < θ₂}` equals the integral of
`W*λ₀` over its positively oriented boundary: the outer arc on the unit circle, minus the inner arc of
radius `r₁`, minus the radial side at angle `θ₂`, plus the radial side at angle `θ₁`. -/
theorem integral_omega0_polarSector_eq {n : ℕ} (W : ℂ → V n)
    (hW : ContDiffOn ℝ 2 W (closedBall 0 1)) (r₁ θ₁ θ₂ : ℝ) (hr₁ : 0 < r₁) (hr₁₁ : r₁ < 1)
    (hθ : θ₁ < θ₂) (hθ₁ : θ₂ ≤ θ₁ + 1) :
    ∫ z in (fun p : ℝ × ℝ => ccwLoop p.1 p.2) '' (Ioo r₁ 1 ×ˢ Ioo θ₁ θ₂),
        omega0 (ds W z) (dt W z) =
      (∫ θ in θ₁..θ₂, liouville (W (ccwLoop 1 θ)) (deriv (fun t => W (ccwLoop 1 t)) θ)) -
        (∫ θ in θ₁..θ₂, liouville (W (ccwLoop r₁ θ)) (deriv (fun t => W (ccwLoop r₁ t)) θ)) -
        (∫ ρ in r₁..1, liouville (W (ccwLoop ρ θ₂)) (deriv (fun s => W (ccwLoop s θ₂)) ρ)) +
        (∫ ρ in r₁..1, liouville (W (ccwLoop ρ θ₁)) (deriv (fun s => W (ccwLoop s θ₁)) ρ)) := by
  sorry

end FiniteEnergyPlane
