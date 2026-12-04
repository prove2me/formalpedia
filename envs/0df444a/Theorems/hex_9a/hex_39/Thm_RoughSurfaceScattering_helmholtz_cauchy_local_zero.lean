-- Prove2me | Theorems.hex_9a.hex_39.Thm_RoughSurfaceScattering_helmholtz_cauchy_local_zero
-- name    : RoughSurfaceScattering.helmholtz_cauchy_local_zero
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T23:00:03.444751+00:00
-- url     : https://prove2.me/theorems/9a3940e8-8bda-5380-8a72-c32b81d71509
-- title:
--   Local vanishing of Helmholtz solutions with zero Cauchy data on a line
-- statement:
--   Let $k>0$, $c<d$, and let $v$ be $C^2$ in the slab $S=\{c<x_2<d\}$ with $\Delta v+k^2v=0$ there. Suppose that for every $t\in\mathbb R$, $v(x)\to0$ and $\partial_2v(x)\to0$ as $x\to(t,c)$ within $S$. Then $v$ vanishes on some nonempty open subset of $S$.
--   *Proof.*
--   1. Since $v$ extends continuously by $0$ to $x_2=c$, the odd reflection $\tilde v(x_1,x_2)=-v(x_1,2c-x_2)$ glues with $v$ to a weak, hence classical and real-analytic, solution of the Helmholtz equation in $\{2c-d<x_2<d\}$ (Schwarz reflection).
--   2. Its Cauchy data on $x_2=c$ vanish. By Holmgren's theorem (or Cauchy–Kovalevskaya uniqueness for analytic solutions), $\tilde v=0$ in a neighbourhood of a segment of the line, in particular on an open subset of $S$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 4.2 ('v_+ = 0 and d_2 v_+ = 0 on Gamma_{h_-}, which indicates by Holmgren's uniqueness theorem ...'); Holmgren's uniqueness theorem and the Schwarz reflection principle for the Helmholtz equation.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

/-- Holmgren / reflection (local step): a Helmholtz solution in a slab `c < x₂ < d` whose Cauchy
data `(v, ∂₂v)` tend to zero at every point of the line `x₂ = c` vanishes on some nonempty open
subset of the slab. -/
theorem helmholtz_cauchy_local_zero (k : ℝ) (hk : 0 < k) (c d : ℝ) (hcd : c < d) (v : R2 → ℂ)
    (hv : ContDiffOn ℝ 2 v {x | c < x 1 ∧ x 1 < d})
    (hH : IsHelmholtzOn {x | c < x 1 ∧ x 1 < d} k v)
    (h0 : ∀ t : ℝ, Tendsto v (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0))
    (h1 : ∀ t : ℝ, Tendsto (fun x => fderiv ℝ v x (pt 0 1))
      (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0)) :
    ∃ V : Set R2, IsOpen V ∧ V.Nonempty ∧ V ⊆ {x | c < x 1 ∧ x 1 < d} ∧ ∀ x ∈ V, v x = 0 := by
  sorry

end RoughSurfaceScattering
