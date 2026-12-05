-- Prove2me | Theorems.hex_a5.hex_a7.Thm_RoughSurfaceScattering_Gimp_far_impedance_part_decay
-- name    : RoughSurfaceScattering.Gimp_far_impedance_part_decay
-- status  : Proved
-- author  : @もち
-- created : 2026-12-05T01:42:02.938872+00:00
-- url     : https://prove2.me/theorems/a5a7d9c2-e141-5965-9885-2d9a9aae0d7c
-- title:
--   Far decay of the impedance part of the impedance Green's function
-- statement:
--   Let $k>0$, $a<B$, and $y'_a=(y_1,2a-y_2)$. For $x,y$ with $a<x_2,y_2\le B$ consider, for a kernel $K(x,y)$, the six quantities $|K|$, $\|\nabla_xK\|$, $\|\nabla_x^2K\|$, $|\partial_vK|$, $\|\nabla_x\partial_vK\|$, $\|\nabla_x^2\partial_vK\|$, where $\partial_v$ is the derivative in $y$ in a direction $v$ with $|v|\le1$. For $K(x,y)=2\Phi_k(x,y'_a)+P_k^+(x-y'_a)$ there are $R$ and $C$ such that all six quantities are $\le C(1+|x_1-y_1|)^{-3/2}$ whenever $|x_1-y_1|\ge R$.
--
--   *Proof sketch (Chandler-Wilde 1997).* We have $P_k^+(z)=-2\Phi_k(z)+O(|z|^{-3/2})$ uniformly for bounded $z_2\ge0$, with the same for derivatives. This follows from the Laplace-type integral representation of $P_k^+$ by a Watson-lemma expansion at the endpoint $t=0$. The factor $t^{-1/2}$ gives the leading term, which cancels $2\Phi_k$.
-- source:
--   S. N. Chandler-Wilde, The impedance boundary value problem for the Helmholtz equation in a half-plane, Math. Methods Appl. Sci. 20 (1997) 813-840 (bounds on G^{(I)} and its derivatives, O(|x_1-y_1|^{-3/2})); S. N. Chandler-Wilde, C. R. Ross and B. Zhang, Proc. R. Soc. Lond. A 455 (1999); C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Far-field decay of the impedance part `2Φ(x,y'_a) + P_k^+(x - y'_a)` of `Gimp`,
with the same six quantities as `Gimp_offdiag_far_decay`. -/
theorem Gimp_far_impedance_part_decay (k : ℝ) (hk : 0 < k) (a B : ℝ) :
    ∃ R C : ℝ, ∀ x y : R2, a < x 1 → x 1 ≤ B → a < y 1 → y 1 ≤ B → R ≤ |x 0 - y 0| →
      ∀ v : R2, ‖v‖ ≤ 1 →
      ‖(2 * Phi k x (refl a y) + Pimp k 1 (x - refl a y))‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x' => (2 * Phi k x' (refl a y) + Pimp k 1 (x' - refl a y))) x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x'' => fderiv ℝ (fun x' => (2 * Phi k x' (refl a y) + Pimp k 1 (x' - refl a y))) x'') x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun y' => (2 * Phi k x (refl a y') + Pimp k 1 (x - refl a y'))) y v‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x' => fderiv ℝ (fun y' => (2 * Phi k x' (refl a y') + Pimp k 1 (x' - refl a y'))) y v) x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x'' => fderiv ℝ (fun x' => fderiv ℝ (fun y' => (2 * Phi k x' (refl a y') + Pimp k 1 (x' - refl a y'))) y v) x'')
          x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) := by
  sorry

end RoughSurfaceScattering
