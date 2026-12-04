-- Prove2me | Theorems.hex_99.hex_cb.Thm_RoughSurfaceScattering_helmholtz_radial_mean_bump
-- name    : RoughSurfaceScattering.helmholtz_radial_mean_bump
-- status  : Open
-- author  : @もち
-- created : 2026-12-04T05:20:56.654326+00:00
-- url     : https://prove2.me/theorems/99cb77d2-6324-4cdb-b199-32b825b7e4de
-- title:
--   Mean-value property of Helmholtz solutions against small radial bumps
-- statement:
--   For every $k\in\mathbb R$ there is $\delta_0>0$ with the following property. For every normalised smooth bump $\rho$ centred at $0$ with outer radius $r\le\delta_0$, there is a constant $c\neq0$, depending only on $\rho$ and $k$, such that
--   $$\int\rho(y)\,w(x-y)\,dy=c\,w(x)$$
--   for every open $V$, every $C^2$ solution $w$ of $\Delta w+k^2w=0$ on $V$, and every $x$ with $\overline B(x,r)\subseteq V$.
--
--   *Proof sketch.*
--   1. **Circle means.** The circle mean $m(s)=\frac1{2\pi}\int_0^{2\pi}w(x+s e_\theta)\,d\theta$ satisfies the radial Bessel equation $m''+s^{-1}m'+k^2m=0$, with $m(0)=w(x)$ and $m$ regular at $0$. This follows from Green's identity on discs. Hence $m(s)=J_0(ks)\,w(x)$ (Courant–Hilbert).
--   2. **Polar coordinates.** The bump $\rho(y)=\hat\rho(|y|)$ is radial, so
--   $$\int\rho(y)\,w(x-y)\,dy=\Big(\int_0^r 2\pi s\,\hat\rho(s)\,J_0(ks)\,ds\Big)\,w(x)=c\,w(x).$$
--   3. **$c\neq0$.** Take $\delta_0=1/(|k|+1)$. Then $|k|s<1<j_{0,1}\approx2.405$ on the support, so $J_0(ks)>0$ there. With $\rho\ge0$ and $\int\rho=1$, this gives $c>0$.
-- source:
--   R. Courant and D. Hilbert, Methods of Mathematical Physics II, Ch. IV, Sec. 3 (mean value theorem for the reduced wave equation: circle means equal J_0(kr)u(x)); G. B. Folland, Introduction to Partial Differential Equations, proof of Thm. 6.33; D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Ch. 2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem helmholtz_radial_mean_bump (k : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ ρ : ContDiffBump (0 : R2), ρ.rOut ≤ δ0 →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ (V : Set R2) (w : R2 → ℂ), IsOpen V → ContDiffOn ℝ 2 w V →
        IsHelmholtzOn V k w → ∀ x : R2, Metric.closedBall x ρ.rOut ⊆ V →
          ∫ y, (ρ.normed volume y : ℂ) * w (x - y) = c * w x := by
  sorry

end RoughSurfaceScattering
