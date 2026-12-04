-- Prove2me | Theorems.hex_c6.hex_dc.Thm_RoughSurfaceScattering_Gimp_offdiag_near_bound
-- name    : RoughSurfaceScattering.Gimp_offdiag_near_bound
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T10:47:37.927902+00:00
-- url     : https://prove2.me/theorems/c6dce49f-0548-5370-9447-117202b8f2d1
-- title:
--   Uniform bounds for the impedance Green's function at bounded horizontal separation
-- statement:
--   Let $k>0$, $a<B$, and $G=G^{+(I)}_k(\cdot,\cdot;a)$ (`Gimp k a 1`). For $x,y$ with $a<x_2,y_2\le B$ consider the six quantities
--   $$|G(x,y)|,\quad\|\nabla_xG\|,\quad\|\nabla_x^2G\|,\quad|\partial_vG|,\quad\|\nabla_x\partial_vG\|,\quad\|\nabla_x^2\partial_vG\|,$$
--   where $\partial_v$ is the derivative in $y$ in a direction $v$ with $|v|\le1$. For every $\varepsilon>0$ and $R$ there is $C$ such that all six quantities are $\le C$ whenever $|x-y|\ge\varepsilon$ and $|x_1-y_1|\le R$.
--
--   *Proof sketch.*
--   1. $G$ is invariant under simultaneous horizontal translation of $x$ and $y$, so we may take $x_1=0$.
--   2. The remaining parameters lie in a compact set $K=\{x_2,y_2\in[a,B],\ |y_1|\le R,\ |x-y|\ge\varepsilon\}$.
--   3. On a neighbourhood of $K$ the function $G$ is jointly $C^\infty$:
--      - $\Phi_k(x,y)$ is smooth for $x\ne y$;
--      - $\Phi_k(x,y'_a)$ and $P^+_k(x-y'_a)$ are smooth for $z=x-y'_a\ne0$ with $|z|+z_2>0$. This holds on $K$, since there $z_2=x_2+y_2-2a\ge0$, and $z=0$ would force $x=y$.
--   4. The six partial derivatives are continuous on $K$, hence bounded.
-- source:
--   S. N. Chandler-Wilde, The impedance boundary value problem for the Helmholtz equation in a half-plane, Math. Methods Appl. Sci. 20 (1997) 813-840 (bounds (2.x) on G^{(I)} and its derivatives: O(|x_1-y_1|^{-3/2})); S. N. Chandler-Wilde, C. R. Ross and B. Zhang, Proc. R. Soc. Lond. A 455 (1999), Lemma 2.x; C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 2 (eq. (2.9)-(2.10)).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Near-field part of `Gimp_offdiag_decay`: on the region `|x₁ - y₁| ≤ R`, `|x - y| ≥ ε`,
`a < x₂, y₂ ≤ B`, the impedance Green's function and its derivatives are uniformly bounded. -/
theorem Gimp_offdiag_near_bound (k : ℝ) (hk : 0 < k) (a B ε R : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x y : R2, a < x 1 → x 1 ≤ B → a < y 1 → y 1 ≤ B → ε ≤ ‖x - y‖ →
      |x 0 - y 0| ≤ R → ∀ v : R2, ‖v‖ ≤ 1 →
      ‖Gimp k a 1 x y‖ ≤ C ∧
      ‖fderiv ℝ (fun x' => Gimp k a 1 x' y) x‖ ≤ C ∧
      ‖fderiv ℝ (fun x'' => fderiv ℝ (fun x' => Gimp k a 1 x' y) x'') x‖ ≤ C ∧
      ‖fderiv ℝ (fun y' => Gimp k a 1 x y') y v‖ ≤ C ∧
      ‖fderiv ℝ (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y v) x‖ ≤ C ∧
      ‖fderiv ℝ (fun x'' => fderiv ℝ (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y v) x'')
          x‖ ≤ C := by
  sorry

end RoughSurfaceScattering
