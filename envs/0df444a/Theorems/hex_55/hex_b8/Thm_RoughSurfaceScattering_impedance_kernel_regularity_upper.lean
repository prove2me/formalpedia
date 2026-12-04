-- Prove2me | Theorems.hex_55.hex_b8.Thm_RoughSurfaceScattering_impedance_kernel_regularity_upper
-- name    : RoughSurfaceScattering.impedance_kernel_regularity_upper
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T16:06:18.49635+00:00
-- url     : https://prove2.me/theorems/55b81ac2-c07d-5460-890a-c65812a9c996
-- title:
--   Regularity of the impedance Green's function kernels for points above the interface
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $a<\inf f$, $G=G_k^{+(I)}(\cdot,\cdot;a)$, and let $n'(t)$ be the unit normal at $(t,f(t))$ pointing into $D^+$. For every $z\in D^+$:
--   - for every $t\in\mathbb R$, the maps $z'\mapsto G(z',(t,f(t)))$ and $z'\mapsto\partial_{n'(t)}G(z',\cdot)(t,f(t))$ are differentiable at $z$;
--   - the maps $t\mapsto G(z,(t,f(t)))$, $t\mapsto\partial_{n'(t)}G(z,\cdot)(t,f(t))$, $t\mapsto\nabla_zG(z,(t,f(t)))$ and $t\mapsto\nabla_z\partial_{n'(t)}G(z,\cdot)(t,f(t))$ are continuous.
--
--   *Proof (paper/[42]).* $G^{+(I)}(x,y)=\Phi_k(x,y)-\Phi_k(x,y'_a)+P_k^+(x-y'_a)$ is smooth in $(x,y)$ for $x\ne y$ with $x,y\in U_a^+$. Here $z\in D^+$ is not on $\Gamma$, and $t\mapsto(t,f(t))$ and $t\mapsto n'(t)$ are continuous because $f\in C^1$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 2 (impedance Green's function G^{+(I)}_k(x, y; a), (2.8)) and Section 4 (layer potentials), with the smoothness of G^{+(I)} off the diagonal from [42] (Zhang & Chandler-Wilde).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Section 2 / Section 4 ([42]): the impedance Green's function `G = G_k^{+(I)}(·,·;a)` is smooth
off the diagonal in `U_a^+ × U_a^+`. For `z ∈ D^+` and `y = (t, f(t)) ∈ Γ`, the kernels `G(z,y)` and
`∂G(z,y)/∂n'(y)` are differentiable in `z`, and they and their `z`-derivatives depend continuously on
the parameter `t`. -/
theorem impedance_kernel_regularity_upper (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (a : ℝ) (ha : a < finf f) (z : R2) (hz : z ∈ Dplus f) :
    (∀ t : ℝ, DifferentiableAt ℝ (fun z' => Gimp k a 1 z' (gpt f t)) z ∧
      DifferentiableAt ℝ (fun z' => fderiv ℝ (fun y => Gimp k a 1 z' y) (gpt f t) (normalUp f t)) z) ∧
    Continuous (fun t => Gimp k a 1 z (gpt f t)) ∧
    Continuous (fun t => fderiv ℝ (fun y => Gimp k a 1 z y) (gpt f t) (normalUp f t)) ∧
    Continuous (fun t => fderiv ℝ (fun z' => Gimp k a 1 z' (gpt f t)) z) ∧
    Continuous (fun t => fderiv ℝ (fun z' => fderiv ℝ (fun y => Gimp k a 1 z' y) (gpt f t)
      (normalUp f t)) z) := by
  sorry

end RoughSurfaceScattering
