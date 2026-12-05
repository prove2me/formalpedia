-- Prove2me | Theorems.hex_d3.hex_ce.Thm_RoughSurfaceScattering_Gimp_offdiag_far_decay
-- name    : RoughSurfaceScattering.Gimp_offdiag_far_decay
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T10:47:38.215342+00:00
-- url     : https://prove2.me/theorems/d3ce5b00-7966-522d-baf2-faff4d66ab90
-- title:
--   Decay of the impedance Green's function and its derivatives at large horizontal separation
-- statement:
--   Let $k>0$, $a<B$, and $G=G^{+(I)}_k(\cdot,\cdot;a)$ (`Gimp k a 1`). For $x,y$ with $a<x_2,y_2\le B$ consider the six quantities
--   $$|G(x,y)|,\quad\|\nabla_xG\|,\quad\|\nabla_x^2G\|,\quad|\partial_vG|,\quad\|\nabla_x\partial_vG\|,\quad\|\nabla_x^2\partial_vG\|,$$
--   where $\partial_v$ is the derivative in $y$ in a direction $v$ with $|v|\le1$. There are $R$ and $C$ such that all six quantities are $\le C(1+|x_1-y_1|)^{-3/2}$ whenever $|x_1-y_1|\ge R$.
--
--   *Proof sketch (Chandler-Wilde 1997).*
--   1. Write $G=[\Phi_k(x,y)-\Phi_k(x,y'_a)]+[2\Phi_k(x,y'_a)+P^+_k(x-y'_a)]$.
--   2. First bracket: by the Hankel asymptotics $H^{(1)}_0(kr)=\sqrt{2/(\pi kr)}\,e^{i(kr-\pi/4)}(1+O(r^{-1}))$, and since $|x-y|-|x-y'_a|=O(1/|x_1-y_1|)$ for bounded heights, this bracket and its derivatives are $O(|x_1-y_1|^{-3/2})$.
--   3. Second bracket: $P^+_k(z)=-2\Phi_k(z)+O(|z|^{-3/2})$ uniformly for bounded $z_2\ge0$, with the same for derivatives. This follows from the integral representation by a steepest-descent / Watson-lemma expansion at $t=0$, where the factor $t^{-1/2}$ gives the leading term.
-- source:
--   S. N. Chandler-Wilde, The impedance boundary value problem for the Helmholtz equation in a half-plane, Math. Methods Appl. Sci. 20 (1997) 813-840 (bounds (2.x) on G^{(I)} and its derivatives: O(|x_1-y_1|^{-3/2})); S. N. Chandler-Wilde, C. R. Ross and B. Zhang, Proc. R. Soc. Lond. A 455 (1999), Lemma 2.x; C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 2 (eq. (2.9)-(2.10)).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Far-field part of `Gimp_offdiag_decay`: for horizontal separation `|x₁ - y₁| ≥ R`
(with `R` large), the impedance Green's function and its derivatives decay like
`(1 + |x₁ - y₁|)^{-3/2}`, uniformly for `a < x₂, y₂ ≤ B`. -/
theorem Gimp_offdiag_far_decay (k : ℝ) (hk : 0 < k) (a B : ℝ) :
    ∃ R C : ℝ, ∀ x y : R2, a < x 1 → x 1 ≤ B → a < y 1 → y 1 ≤ B → R ≤ |x 0 - y 0| →
      ∀ v : R2, ‖v‖ ≤ 1 →
      ‖Gimp k a 1 x y‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x' => Gimp k a 1 x' y) x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x'' => fderiv ℝ (fun x' => Gimp k a 1 x' y) x'') x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun y' => Gimp k a 1 x y') y v‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y v) x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x'' => fderiv ℝ (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y v) x'')
          x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) := by
  sorry

end RoughSurfaceScattering
