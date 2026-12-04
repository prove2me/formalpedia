-- Prove2me | Theorems.hex_55.hex_6d.Thm_RoughSurfaceScattering_helmholtz_circle_mean_flux
-- name    : RoughSurfaceScattering.helmholtz_circle_mean_flux
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T05:58:02.601608+00:00
-- url     : https://prove2.me/theorems/556d6e77-1d19-5b7d-a6f7-766f1eb09f34
-- title:
--   Integrated Bessel equation for circle means of a Helmholtz solution
-- statement:
--   Let $V\subseteq\mathbb R^2$ be open, let $w\in C^2(V)$ solve $\Delta w+k^2w=0$ in $V$, and let $\overline B(x,R)\subseteq V$ with $R>0$. Put
--   $$M(s)=\int_0^{2\pi}w\big(x+s(\cos\theta,\sin\theta)\big)\,d\theta .$$
--   Then $M$ is continuous on $[0,R]$, and for every $s\in(0,R)$ it is differentiable at $s$ with
--   $$s\,M'(s)=-k^2\int_0^s t\,M(t)\,dt .$$
--
--   *Proof sketch* (Evans 2.2.2).
--   1. Differentiate under the integral sign: $M'(s)=\int_0^{2\pi}\nabla w(x+se_\theta)\cdot e_\theta\,d\theta$. Hence $sM'(s)$ is the flux of $\nabla w$ through $\partial B(x,s)$.
--   2. By the divergence theorem (e.g. the Proved `divergence_annulus`/`divergence_halfdisc` pattern on discs), this flux equals $\int_{B(x,s)}\Delta w=-k^2\int_{B(x,s)}w$.
--   3. In polar coordinates, $\int_{B(x,s)}w=\int_0^s t\,M(t)\,dt$.
--   4. Continuity of $M$ on $[0,R]$ follows from continuity of $w$ on the compact disc.
-- source:
--   R. Courant and D. Hilbert, Methods of Mathematical Physics II, Ch. IV, Sec. 3 (derivation of the Darboux/Bessel equation for spherical means); L. C. Evans, Partial Differential Equations, Sec. 2.2.2 (proof of the mean value property via d/dr of circle averages).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology Set

namespace RoughSurfaceScattering

theorem helmholtz_circle_mean_flux (k : ℝ) (V : Set R2) (hV : IsOpen V) (w : R2 → ℂ)
    (hw : ContDiffOn ℝ 2 w V) (hH : IsHelmholtzOn V k w) (x : R2) (R : ℝ) (hR : 0 < R)
    (hxR : Metric.closedBall x R ⊆ V) :
    ContinuousOn (fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        w (x + pt (s * Real.cos θ) (s * Real.sin θ))) (Icc 0 R) ∧
      ∀ s ∈ Ioo 0 R, ∃ d : ℂ,
        HasDerivAt (fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi),
          w (x + pt (s * Real.cos θ) (s * Real.sin θ))) d s ∧
        (s : ℂ) * d = -((k : ℂ) ^ 2) * ∫ t in (0 : ℝ)..s, (t : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), w (x + pt (t * Real.cos θ) (t * Real.sin θ)) := by
  sorry

end RoughSurfaceScattering
