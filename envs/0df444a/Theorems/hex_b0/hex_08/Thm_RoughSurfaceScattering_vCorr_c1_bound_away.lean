-- Prove2me | Theorems.hex_b0.hex_08.Thm_RoughSurfaceScattering_vCorr_c1_bound_away
-- name    : RoughSurfaceScattering.vCorr_c1_bound_away
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T14:33:55.703152+00:00
-- url     : https://prove2.me/theorems/b008c705-3261-52c1-b97c-efa93492161c
-- title:
--   The correction v_j is uniformly C^1 away from x0
-- statement:
--   Let $f\in BC^{1,1}\cap C^{2,\lambda}$, $x_0=(s_0,f(s_0))$, $n_0=n(x_0)$, and for $j\ge1$ let $x_j=x_0-\frac\delta jn_0$, $y_j=x_0+\frac\delta jn_0$ and
--   $$v_j(x)=\frac{2\mu(1-\mu)}{(\mu+1)^2}\int_{\partial D_0}\frac{\partial\Phi_0(x,y)}{\partial\nu(y)}\big(\nabla\Phi_0(y,x_j)+\nabla\Phi_0(y,y_j)\big)\cdot n_0\,ds(y).$$
--   There is $\delta_0>0$ such that for $0<\delta<\delta_0$ and every bounded $C^{2,\lambda}$ domain $D_0$ with $B_{2\delta}(x_0)\cap D^-\subseteq D_0\subseteq D^-$, there is $C$ with
--   $$|v_j(x)|\le C,\qquad|\nabla v_j(x)|\le C\qquad(x\in D_0\setminus\overline{B}_{3\delta/2}(x_0),\ j\ge1).$$
--   *Proof sketch.* The density $g_j=(\nabla\Phi_0(\cdot,x_j)+\nabla\Phi_0(\cdot,y_j))\cdot n_0$ is bounded on $\partial D_0$ uniformly in $j$ (reflection cancellation), and is uniformly $C^{1,\alpha}$ on $\partial D_0\setminus B_{5\delta/4}(x_0)$, where the poles are at distance at least $\delta/4$. Split the potential with a cutoff. The part supported near $x_0$ has a kernel that is smooth for $|x-x_0|>3\delta/2$, so it is $C^1$-bounded there. The remaining part has a $C^{1,\alpha}$ density, and the double-layer potential is then $C^{1}$ up to the $C^2$ boundary (Colton–Kress, Kress Thm. 6.18), with bounds in terms of the $C^{1,\alpha}$ norm.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 5.3 (estimate of v_j away from x_0); regularity of the double-layer potential with Hoelder-continuous density on a C^2 boundary (D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Theorem 3.3 / R. Kress, Linear Integral Equations, Theorem 6.18).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Theorem 5.3 (proof): away from `x₀` the correction `v_j` is uniformly `C¹`: on
`D₀ \ B̄_{3δ/2}(x₀)` its value and gradient are bounded independently of `j`, because the density
`(∇Φ₀(·,x_j) + ∇Φ₀(·,y_j))·n₀` is uniformly `C^{1,α}` on `∂D₀ \ B_{5δ/4}(x₀)` and bounded on all of
`∂D₀`, and the double-layer potential with a `C^{1,α}` density is `C¹` up to a `C²` boundary. -/
theorem vCorr_c1_bound_away (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hf2 : IsC2Lambda lam f)
    (μ : ℝ) (s0 : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ D0 : Set R2, IsC2LambdaDomain lam D0 →
        Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 → D0 ⊆ Dminus f →
          ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ x ∈ D0 \ Metric.closedBall (gpt f s0) (3 * δ / 2),
            ‖vCorr μ D0 (normal f s0) (gpt f s0 - (δ / (j : ℝ)) • normal f s0)
                (gpt f s0 + (δ / (j : ℝ)) • normal f s0) x‖ ≤ C ∧
            ‖fderiv ℝ (vCorr μ D0 (normal f s0) (gpt f s0 - (δ / (j : ℝ)) • normal f s0)
                (gpt f s0 + (δ / (j : ℝ)) • normal f s0)) x‖ ≤ C := by
  sorry

end RoughSurfaceScattering
