-- Prove2me | Theorems.hex_cc.hex_1d.Thm_PeskirShiryaev_UltimateMaximum_gaussian_max_square_bound
-- name    : PeskirShiryaev.UltimateMaximum.gaussian_max_square_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:46:14.93671+00:00
-- url     : https://prove2.me/theorems/cc1d3169-64f8-51a4-922a-5bceaba878bb
-- title:
--   Quadratic lower bound for $\mathbb E\max(d,\sqrt u|N|)^2$
-- statement:
--   Let $N$ be a standard normal random variable and, for $u\ge0$ and $d\in\mathbb R$, put
--
--   $$G(u,d)=\mathbb E\max\big(d,\sqrt u\,|N|\big)^2 .$$
--
--   Let $z_*>0$ be the unique root of $4\Phi(z)-2z\varphi(z)-3=0$ (Eq. (30.1.5)) and $c_*=2\Phi(z_*)-1$. Then:
--
--   1. for $u,d\ge 0$ the integrand is integrable and $G(u,d)\le d^2+u$;
--   2. $G$ is jointly continuous in $(u,d)\in\mathbb R^2$ (with $\sqrt u=0$ for $u<0$);
--   3. for all $u,d\ge0$,
--   $$G(u,d)\ \ge\ c_*\,(u+d^2);$$
--   4. equality holds on the boundary $d=z_*\sqrt u$: $\;G(u,z_*\sqrt u)=c_*\,(u+z_*^2u)$.
--
--   With $u=1-t$ and $d$ the current drawdown, $G(1-t,d)$ is the conditional mean squared distance $\mathbb E[(S_1-B_t)^2\mid\mathcal F_t]$ on $\{S_t-B_t=d\}$. Writing $z=d/\sqrt u$, item 3 is the inequality $g(z)\ge c_*(1+z^2)$ for $g(z)=z^2(2\Phi(z)-1)+2z\varphi(z)+2(1-\Phi(z))$, whose minimum ratio is attained exactly at the optimal stopping level $z_*$ of Theorem 30.1; together with the martingale property of $D_t^2-t$ it yields the value $V_*=2\Phi(z_*)-1$ in Theorem 30.1.
--
--   **Formalization Note** Integrals are Bochner integrals against `gaussianReal 0 1`; `criticalLevel` is $z_*$ and `Phi` is the standard normal distribution function.
-- source:
--   Peskir & Shiryaev, Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), Section 30.1, pp. 442-445: Theorem 30.1 (value 2Φ(z*)−1), root equation (30.1.5); here the value is obtained by comparing E[(S_1−B_t)^2|F_t] with c*(1−t+D_t^2).

import Mathlib
import Definitions.hex_e8.hex_09.Def_PeskirShiryaev_UltimateMaximum_predictionModel

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PeskirShiryaev.UltimateMaximum
theorem gaussian_max_square_bound :
    (∀ u d : ℝ, 0 ≤ u → 0 ≤ d →
      Integrable (fun x => max d (Real.sqrt u * |x|) ^ 2) (gaussianReal 0 1) ∧
      ∫ x, max d (Real.sqrt u * |x|) ^ 2 ∂(gaussianReal 0 1) ≤ d ^ 2 + u) ∧
    Continuous (fun p : ℝ × ℝ => ∫ x, max p.2 (Real.sqrt p.1 * |x|) ^ 2 ∂(gaussianReal 0 1)) ∧
    (∀ u d : ℝ, 0 ≤ u → 0 ≤ d →
      (2 * Phi criticalLevel - 1) * (u + d ^ 2) ≤
        ∫ x, max d (Real.sqrt u * |x|) ^ 2 ∂(gaussianReal 0 1)) ∧
    (∀ u : ℝ, 0 ≤ u →
      ∫ x, max (criticalLevel * Real.sqrt u) (Real.sqrt u * |x|) ^ 2 ∂(gaussianReal 0 1) =
        (2 * Phi criticalLevel - 1) * (u + (criticalLevel * Real.sqrt u) ^ 2)) := by sorry

end PeskirShiryaev.UltimateMaximum
