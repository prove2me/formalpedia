-- Prove2me | Theorems.hex_78.hex_09.Thm_RoughSurfaceScattering_Gimp_far_mirror_difference_decay
-- name    : RoughSurfaceScattering.Gimp_far_mirror_difference_decay
-- status  : Proved
-- author  : @もち
-- created : 2026-12-05T01:42:02.867007+00:00
-- url     : https://prove2.me/theorems/7809be9c-6447-538c-94e9-619515c98d06
-- title:
--   Far decay of the Dirichlet half-plane part of the impedance Green's function
-- statement:
--   Let $k>0$, $a<B$, and $y'_a=(y_1,2a-y_2)$. For $x,y$ with $a<x_2,y_2\le B$ consider, for a kernel $K(x,y)$, the six quantities $|K|$, $\|\nabla_xK\|$, $\|\nabla_x^2K\|$, $|\partial_vK|$, $\|\nabla_x\partial_vK\|$, $\|\nabla_x^2\partial_vK\|$, where $\partial_v$ is the derivative in $y$ in a direction $v$ with $|v|\le1$. For $K(x,y)=\Phi_k(x,y)-\Phi_k(x,y'_a)$ there are $R$ and $C$ such that all six quantities are $\le C(1+|x_1-y_1|)^{-3/2}$ whenever $|x_1-y_1|\ge R$.
--
--   This and `Gimp_far_impedance_part_decay` give `Gimp_offdiag_far_decay`, since $G=K+[2\Phi_k(x,y'_a)+P_k^+(x-y'_a)]$.
--
--   *Proof sketch.* Use the Hankel asymptotics $H_0^{(1)}(kr)=\sqrt{2/(\pi kr)}e^{i(kr-\pi/4)}(1+O(r^{-1}))$, with the same for derivatives. For bounded heights, $|x-y|-|x-y'_a|=O(1/|x_1-y_1|)$ and the unit directions differ by $O(1/|x_1-y_1|)$. The leading $r^{-1/2}$ terms therefore cancel up to $O(r^{-3/2})$.
-- source:
--   S. N. Chandler-Wilde, The impedance boundary value problem for the Helmholtz equation in a half-plane, Math. Methods Appl. Sci. 20 (1997) 813-840 (bounds on G^{(I)} and its derivatives, O(|x_1-y_1|^{-3/2})); S. N. Chandler-Wilde, C. R. Ross and B. Zhang, Proc. R. Soc. Lond. A 455 (1999); C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Far-field decay of the mirror-image (Dirichlet half-plane) part `Φ(x,y) - Φ(x,y'_a)` of `Gimp`,
with the same six quantities as `Gimp_offdiag_far_decay`. -/
theorem Gimp_far_mirror_difference_decay (k : ℝ) (hk : 0 < k) (a B : ℝ) :
    ∃ R C : ℝ, ∀ x y : R2, a < x 1 → x 1 ≤ B → a < y 1 → y 1 ≤ B → R ≤ |x 0 - y 0| →
      ∀ v : R2, ‖v‖ ≤ 1 →
      ‖(Phi k x y - Phi k x (refl a y))‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x' => (Phi k x' y - Phi k x' (refl a y))) x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x'' => fderiv ℝ (fun x' => (Phi k x' y - Phi k x' (refl a y))) x'') x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun y' => (Phi k x y' - Phi k x (refl a y'))) y v‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x' => fderiv ℝ (fun y' => (Phi k x' y' - Phi k x' (refl a y'))) y v) x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x'' => fderiv ℝ (fun x' => fderiv ℝ (fun y' => (Phi k x' y' - Phi k x' (refl a y'))) y v) x'')
          x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) := by
  sorry

end RoughSurfaceScattering
