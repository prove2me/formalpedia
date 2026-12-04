-- Prove2me | Theorems.hex_a5.hex_e3.Thm_RoughSurfaceScattering_Pimp_helmholtz_shift
-- name    : RoughSurfaceScattering.Pimp_helmholtz_shift
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T00:54:10.389107+00:00
-- url     : https://prove2.me/theorems/a5e31dd3-6edb-5e71-a52f-f36bc6566762
-- title:
--   The impedance correction term P_k solves the Helmholtz equation
-- statement:
--   Let $k>0$, $\sigma=\pm1$, $r\in\mathbb R^2$, and let $x$ satisfy $\sigma(x_2-r_2)>0$. Then $z\mapsto P_k^{\sigma}(z)$ from (2.8) satisfies $\Delta P_k^\sigma(x-r)+k^2P_k^\sigma(x-r)=0$, where the Laplacian is taken in $x$.
--   *Proof sketch.*
--   1. $P_k^\sigma$ is the Laplace-type integral obtained from the Sommerfeld/plane-wave representation of the impedance-plane correction: $P_k^\sigma(z)=\int(\ldots)e^{ik(z_1\cos\theta+\sigma z_2\sin\theta)}d\theta$ over a deformed contour, i.e. a superposition of plane waves, each solving Helmholtz.
--   2. Alternatively, write $P=e^{ik|z|}\,Q(|z|,\sigma z_2/|z|)$ with the Laplace integral in $t$. Differentiating under the integral (dominated by $t^{-1/2}e^{-k|z|t}$) shows that $\Delta+k^2$ applied to the integrand is an exact $t$-derivative whose boundary terms vanish (Chandler-Wilde & Hothersall 1995).
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 2 (p. 7), eq. (2.8): G = Phi(x,y) + Phi(x,y') + P_k(x-y') is the impedance Green's function, so P_k solves the Helmholtz equation in the half plane; S. N. Chandler-Wilde and A. T. Peplow / Chandler-Wilde & Hothersall, Efficient calculation of the Green function for acoustic propagation above a homogeneous impedance plane, J. Sound Vib. 180 (1995).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem Pimp_helmholtz_shift (k : ℝ) (hk : 0 < k) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (r x : R2)
    (hx : 0 < σ * (x 1 - r 1)) :
    Laplacian.laplacian (fun x' => Pimp k σ (x' - r)) x + (k : ℂ) ^ 2 * Pimp k σ (x - r) = 0 := by
  sorry

end RoughSurfaceScattering
