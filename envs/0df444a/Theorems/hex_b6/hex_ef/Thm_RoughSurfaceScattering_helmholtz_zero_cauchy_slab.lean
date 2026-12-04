-- Prove2me | Theorems.hex_b6.hex_ef.Thm_RoughSurfaceScattering_helmholtz_zero_cauchy_slab
-- name    : RoughSurfaceScattering.helmholtz_zero_cauchy_slab
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T16:58:04.961718+00:00
-- url     : https://prove2.me/theorems/b6efd8ef-e144-5af2-9805-c7445d18d00f
-- title:
--   Helmholtz solutions in a slab with zero Cauchy data on one side vanish
-- statement:
--   Let $k>0$, $c<d$, and let $v$ be $C^2$ in the slab $S=\{c<x_2<d\}$ with $\Delta v+k^2v=0$ there. Suppose $v(x)\to0$ and $\partial_2v(x)\to0$ as $x\to(t,c)$ within $S$, for every $t\in\mathbb R$. Then $v=0$ in $S$.
--   *Proof.*
--   1. Since $v$ extends continuously by $0$ to the line, the odd reflection across $x_2=c$ is a Helmholtz solution in $\{c-(d-c)<x_2<d\}$ (Schwarz reflection).
--   2. It is real-analytic and has zero Cauchy data on $x_2=c$, so it vanishes near the line by Holmgren's theorem (or Cauchy–Kovalevskaya uniqueness).
--   3. Unique continuation in the connected slab gives $v=0$ in $S$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 4.2, (4.8)-(4.13) and the conclusion 'v_+ = 0 and d_2 v_+ = 0 on Gamma_{h_-}, which indicates by Holmgren's uniqueness theorem ...'; Holmgren's uniqueness theorem and unique continuation.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

/-- Holmgren / reflection: a Helmholtz solution in a slab `c < x₂ < d` whose Cauchy data
`(v, ∂₂v)` tend to zero at every point of the line `x₂ = c` vanishes in the slab. -/
theorem helmholtz_zero_cauchy_slab (k : ℝ) (hk : 0 < k) (c d : ℝ) (hcd : c < d) (v : R2 → ℂ)
    (hv : ContDiffOn ℝ 2 v {x | c < x 1 ∧ x 1 < d})
    (hH : IsHelmholtzOn {x | c < x 1 ∧ x 1 < d} k v)
    (h0 : ∀ t : ℝ, Tendsto v (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0))
    (h1 : ∀ t : ℝ, Tendsto (fun x => fderiv ℝ v x (pt 0 1))
      (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0)) :
    ∀ x ∈ {x : R2 | c < x 1 ∧ x 1 < d}, v x = 0 := by
  sorry

end RoughSurfaceScattering
