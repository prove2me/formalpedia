-- Prove2me | Theorems.hex_ce.hex_12.Thm_RoughSurfaceScattering_Gimp_contDiffAt_offdiag
-- name    : RoughSurfaceScattering.Gimp_contDiffAt_offdiag
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T16:27:54.527555+00:00
-- url     : https://prove2.me/theorems/ce128f35-c52c-5345-a23e-9335a6da93b9
-- title:
--   Joint C^2 smoothness of the impedance Green's function off the diagonal
-- statement:
--   Let $k>0$, $a\in\mathbb R$, and let $x\ne y$ with $x_2>a$ and $y_2>a$. Then $(x',y')\mapsto G_k^{+(I)}(x',y';a)=\Phi_k(x',y')+\Phi_k(x',y'_a)+P_k^+(x'-y'_a)$, where $y'_a=(y_1,2a-y_2)$, is $C^2$ in a neighbourhood of $(x,y)$ in $\mathbb R^2\times\mathbb R^2$.
--   *Proof.*
--   - $\Phi_k(x',y')=\frac i4H_0^{(1)}(k|x'-y'|)$ is smooth where $x'\ne y'$, because $H_0^{(1)}$ is analytic on $(0,\infty)$.
--   - $x'\ne y'_a$ near $(x,y)$, since $x_2>a>2a-y_2$.
--   - $z=x-y'_a$ has $z_2=x_2+y_2-2a>0$. For $z\ne0$ with $z_2>0$ the integrand defining $P_k^+$ is smooth in $z$, and its $z$-derivatives are dominated by an integrable function of $t$, because the denominator satisfies $|\,|z|t-i(|z|+z_2)|\ge|z|+z_2>0$. So $P_k^+$ is smooth near $z$ (differentiation under the integral sign, [42]).
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 2, (2.8) (impedance Green's function G^{+(I)}_k(x, y; a) = Phi_k(x,y) + Phi_k(x,y'_a) + P_k^+(x - y'_a)) and (2.6), with smoothness of P_k^+ from [42] (Zhang & Chandler-Wilde).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Section 2, (2.8): off the diagonal, the impedance Green's function is jointly `C²`. -/
theorem Gimp_contDiffAt_offdiag (k : ℝ) (hk : 0 < k) (a : ℝ) (x y : R2) (hxy : x ≠ y)
    (hx : a < x 1) (hy : a < y 1) :
    ContDiffAt ℝ 2 (fun p : R2 × R2 => Gimp k a 1 p.1 p.2) (x, y) := by
  sorry

end RoughSurfaceScattering
