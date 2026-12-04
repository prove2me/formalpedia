-- Prove2me | Theorems.hex_55.hex_27.Thm_RoughSurfaceScattering_Pimp_helmholtz_shift_upper
-- name    : RoughSurfaceScattering.Pimp_helmholtz_shift_upper
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T04:26:05.186046+00:00
-- url     : https://prove2.me/theorems/5527fa3f-7ef8-5aec-931e-adaae8278554
-- title:
--   The impedance correction term P_k solves the Helmholtz equation in the upper half-plane (sigma = +1)
-- statement:
--   Let $k>0$, and let $P_k(z)=P_k^{(+1)}(z)$ be the impedance correction term of eq. (2.7) with $\sigma=+1$. Then for every $r\in\mathbb R^2$, the function $x\mapsto P_k(x-r)$ satisfies
--   $$\Delta P_k(\cdot-r)+k^2P_k(\cdot-r)=0$$
--   at every point $x$ with $x_2>r_2$.
--
--   This is the case $\sigma=+1$ of `Pimp_helmholtz_shift`; the case $\sigma=-1$ follows from it by the reflection $x_2\mapsto-x_2$.
--
--   *Proof sketch.*
--   1. Chandler-Wilde (1997) gives a Fourier representation in the open half-plane $z_2>0$:
--   $$P_k(z)=\frac{\beta}{2\pi}\int_{\mathbb R}\frac{e^{i(\xi z_1+\sqrt{k^2-\xi^2}\,z_2)}}{\sqrt{k^2-\xi^2}\,(\sqrt{k^2-\xi^2}+\beta)}\,d\xi,$$
--   taken in the limiting sense, where $\beta$ is the impedance constant. The Laplace-type integral (2.7) is obtained from it by contour deformation.
--   2. Each exponential solves the Helmholtz equation.
--   3. For $z_2>0$ the integrand decays exponentially in $|\xi|$ for large $|\xi|$, uniformly on compact subsets of $\{z_2>0\}$. This justifies differentiating twice under the integral sign.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, eqs. (2.7)-(2.8); S. N. Chandler-Wilde, Impedance problem for scattering by an infinite rough surface, Math. Methods Appl. Sci. 20 (1997), Sect. 2 (P_k as a Fourier/Laplace superposition of plane and evanescent waves, each solving the Helmholtz equation).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem Pimp_helmholtz_shift_upper (k : ℝ) (hk : 0 < k) (r x : R2)
    (hx : r 1 < x 1) :
    Laplacian.laplacian (fun x' => Pimp k 1 (x' - r)) x + (k : ℂ) ^ 2 * Pimp k 1 (x - r) = 0 := by
  sorry

end RoughSurfaceScattering
