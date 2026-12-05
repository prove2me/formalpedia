-- Prove2me | Theorems.hex_b7.hex_ad.Thm_RoughSurfaceScattering_Gimp_kernel_decay_c2_upper
-- name    : RoughSurfaceScattering.Gimp_kernel_decay_c2_upper
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T04:23:38.918269+00:00
-- url     : https://prove2.me/theorems/b7add288-b715-5652-8130-7ed91dd2cb2f
-- title:
--   C^2 decay of the upper impedance Green's function kernel along the boundary (sigma = +1)
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$ and $a<\inf_t f(t)$. Let $G^{+(I)}_k(x,y;a)$ be the impedance Green's function of the upper half-plane $U_a^+=\{x_2>a\}$, and let $x_0\in U_a^+$ be a point not on $\Gamma=\{(t,f(t))\}$. Then there are $r>0$ and $C$ such that for all $x\in B(x_0,r)$ and all $t\in\mathbb R$:
--   - $G(x,\gamma(t))$ and its first and second $x$-derivatives are bounded by $C(1+|x_{0,1}-t|)^{-3/2}$;
--   - the same bound holds for the normal derivative $\partial_{n(\gamma(t))}G(x,\gamma(t))$, with $n$ the upward normal, and its first and second $x$-derivatives.
--
--   Here $\gamma(t)=(t,f(t))$.
--
--   This is the case $\sigma=+1$ of `Gimp_kernel_decay_c2`; the case $\sigma=-1$ follows from it by the reflection $x_2\mapsto-x_2$.
--
--   *Proof sketch.*
--   1. Write $G=\Phi_k(x,y)-\Phi_k(x,y')+P_k(x-y')$, with $y'$ the reflection of $y$ in $\{x_2=a\}$.
--   2. Large-argument asymptotics of $H_0^{(1)}$ give the $|x-y|^{-3/2}$ decay of $\Phi_k(x,y)-\Phi_k(x,y')$ when $|x_1-y_1|\to\infty$ and $x_2,y_2$ are bounded. The $P_k$ term decays at the same rate by Chandler-Wilde (1997), Lemma 2.2.
--   3. All of these bounds hold together with derivatives, uniformly for $x$ near $x_0$ and $y\in\Gamma$ (note $|y_2|\le\sup|f|$).
--   4. Near $t\approx x_{0,1}$ the bound is just continuity, since $x_0\notin\Gamma$ and $B(x_0,r)$ stays away from $\Gamma$ and from $y'$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Lemma 2.1 / eq. (2.8)-(2.10) (decay $|G(x,y)|\lesssim(1+|x_1-y_1|)^{-3/2}$ with derivatives); S. N. Chandler-Wilde, Impedance problem for scattering by an infinite rough surface, Math. Methods Appl. Sci. 20 (1997), Thm. 2.1 and Lemma 2.2 (asymptotics of the impedance half-plane Green's function).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- (2.6) and [42]: away from `Γ`, the impedance Green's function `G_k^{±(I)}(x, y; a)` with
`y = (t, f(t)) ∈ Γ` and its normal derivative `∂G/∂n'(y)`, together with their first and
second `x`-derivatives, decay like `(1 + |x₁ - t|)^{-3/2}` uniformly for `x` near `x₀`. -/
theorem Gimp_kernel_decay_c2_upper (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (a : ℝ) (haf : ∀ t, a < f t)
    (x0 : R2) (hx0 : a < x0 1) (hΓ : x0 1 ≠ f (x0 0)) :
    ∃ r > (0 : ℝ), ∃ C : ℝ, ∀ x ∈ Metric.ball x0 r, ∀ t : ℝ,
      (‖Gimp k a 1 x (gpt f t)‖ ≤ C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun x' => Gimp k a 1 x' (gpt f t)) x‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun x'' => fderiv ℝ (fun x' => Gimp k a 1 x' (gpt f t)) x'') x‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ))) ∧
      (‖fderiv ℝ (fun y => Gimp k a 1 x y) (gpt f t) (normalUp f t)‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun x' => fderiv ℝ (fun y => Gimp k a 1 x' y) (gpt f t) (normalUp f t)) x‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun x'' => fderiv ℝ
            (fun x' => fderiv ℝ (fun y => Gimp k a 1 x' y) (gpt f t) (normalUp f t)) x'') x‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ))) := by
  sorry

end RoughSurfaceScattering
