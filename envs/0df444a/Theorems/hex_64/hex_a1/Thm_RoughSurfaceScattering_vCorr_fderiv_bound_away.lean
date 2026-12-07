-- Prove2me | Theorems.hex_64.hex_a1.Thm_RoughSurfaceScattering_vCorr_fderiv_bound_away
-- name    : RoughSurfaceScattering.vCorr_fderiv_bound_away
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T23:13:04.064508+00:00
-- url     : https://prove2.me/theorems/64a10fac-5df0-52de-884f-6b55a8e458f0
-- title:
--   Uniform gradient bound for the correction v_j away from x_0
-- statement:
--   Same hypotheses as `vCorr_c1_bound_away`. There is $\delta_0>0$ such that for $0<\delta<\delta_0$ and every $C^{2,\lambda}$ domain $D_0$ with $B_{2\delta}(x_0)\cap D_-\subseteq D_0\subseteq D_-$, where $x_0=(s_0,f(s_0))$, $n_0=\nu(s_0)$, $x_j=x_0-(\delta/j)n_0$ and $y_j=x_0+(\delta/j)n_0$, there is $C$ with $|\nabla v_j(x)|\le C$ for all $j\ge1$ and all $x\in D_0\setminus\overline B_{3\delta/2}(x_0)$. Here $v_j(x)=c_\mu\int_{\partial D_0}\partial_{n(y)}\Phi_0(x,y)\,g_j(y)\,ds(y)$ with $g_j=(\nabla\Phi_0(\cdot,x_j)+\nabla\Phi_0(\cdot,y_j))\cdot n_0$.
--   *Proof sketch.*
--   1. Split $g_j=\chi g_j+(1-\chi)g_j$ with a cutoff $\chi$ supported in $B_{5\delta/4}(x_0)$.
--   2. For $x$ outside $\overline B_{3\delta/2}(x_0)$, the part with $\chi g_j$ has a smooth kernel with derivatives bounded uniformly in $j$, because $\|g_j\|_\infty$ is bounded by `dipole_pair_frontier_bound` and $|\partial D_0|<\infty$.
--   3. On $\partial D_0\setminus B_{5\delta/4}(x_0)$, the density $(1-\chi)g_j$ is uniformly bounded in $C^{1,\alpha}$, since the poles stay at distance $\ge\delta/4$.
--   4. The double-layer potential with a $C^{1,\alpha}$ density on a $C^2$ boundary is $C^1$ up to the boundary, with norm controlled by the $C^{1,\alpha}$ norm of the density (Colton–Kress). Combining steps 2–4 gives a bound uniform in $j$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 5.3 (uniform C^1 bound of v_j away from x_0); regularity of the double-layer potential with C^{1,alpha} density up to a C^2 boundary: D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm. 3.3 / Kress, Linear Integral Equations, Thm. 7.x (gradient of double-layer potential).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem vCorr_fderiv_bound_away (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hf2 : IsC2Lambda lam f)
    (μ : ℝ) (s0 : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ D0 : Set R2, IsC2LambdaDomain lam D0 →
        Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 → D0 ⊆ Dminus f →
          ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ x ∈ D0 \ Metric.closedBall (gpt f s0) (3 * δ / 2),
            ‖fderiv ℝ (vCorr μ D0 (normal f s0) (gpt f s0 - (δ / (j : ℝ)) • normal f s0)
                (gpt f s0 + (δ / (j : ℝ)) • normal f s0)) x‖ ≤ C := by
  sorry

end RoughSurfaceScattering
