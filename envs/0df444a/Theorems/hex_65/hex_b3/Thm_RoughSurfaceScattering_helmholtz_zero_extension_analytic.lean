-- Prove2me | Theorems.hex_65.hex_b3.Thm_RoughSurfaceScattering_helmholtz_zero_extension_analytic
-- name    : RoughSurfaceScattering.helmholtz_zero_extension_analytic
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T02:24:40.94633+00:00
-- url     : https://prove2.me/theorems/65b32a0c-8c5e-5093-a947-f545fe2e5e02
-- title:
--   The zero extension of a Helmholtz solution with vanishing Cauchy data on a line is real-analytic
-- statement:
--   Let $k>0$, $c<d$, and let $v$ be $C^2$ in the strip $S=\{c<x_2<d\}$ with $\Delta v+k^2v=0$ there. Suppose $v\to0$ and $\partial_{x_2}v\to0$ at every point of the line $x_2=c$ (limits taken within $S$). Let $w=v$ on $\{x_2>c\}$ and $w=0$ on $\{x_2\le c\}$. Then $w$ is real-analytic on the half-plane $\{x_2<d\}$.
--   *Proof sketch.*
--   1. Weak solution: for a test function $\chi$ supported in $\{x_2<d\}$, apply Green's second identity on $\{c+\varepsilon<x_2\}$. The boundary terms $\int(\partial_2 v\,\chi-v\,\partial_2\chi)\,dx_1$ on $x_2=c+\varepsilon$ tend to $0$, by the vanishing Cauchy data and a local uniformity argument. So $\int w(\Delta\chi+k^2\chi)=0$, i.e. $w$ is a distributional solution of $\Delta w+k^2w=0$ in $\{x_2<d\}$.
--   2. Elliptic regularity (Weyl's lemma; Hörmander Thm 8.6.1, John Ch. VII): distributional solutions of an elliptic equation with constant coefficients are real-analytic. So $w$ is real-analytic on $\{x_2<d\}$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of uniqueness (unique continuation from vanishing Cauchy data); F. John, Plane Waves and Spherical Means Applied to Partial Differential Equations (1955), Ch. VII (weak solutions of elliptic equations with analytic coefficients are analytic); L. Hormander, The Analysis of Linear Partial Differential Operators I, Thm. 8.6.1 / Weyl's lemma; D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Sect. 2.2 (analyticity of Helmholtz solutions).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem helmholtz_zero_extension_analytic (k : ℝ) (hk : 0 < k) (c d : ℝ) (hcd : c < d)
    (v : R2 → ℂ)
    (hv : ContDiffOn ℝ 2 v {x | c < x 1 ∧ x 1 < d})
    (hH : IsHelmholtzOn {x | c < x 1 ∧ x 1 < d} k v)
    (h0 : ∀ t : ℝ, Tendsto v (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0))
    (h1 : ∀ t : ℝ, Tendsto (fun x => fderiv ℝ v x (pt 0 1))
      (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0)) :
    AnalyticOnNhd ℝ (fun x : R2 => if c < x 1 then v x else 0) {x | x 1 < d} := by
  sorry

end RoughSurfaceScattering
