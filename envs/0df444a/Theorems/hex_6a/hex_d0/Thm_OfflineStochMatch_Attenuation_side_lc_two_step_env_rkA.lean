-- Prove2me | Theorems.hex_6a.hex_d0.Thm_OfflineStochMatch_Attenuation_side_lc_two_step_env_rkA
-- name    : OfflineStochMatch.Attenuation.side_lc_two_step_env_rkA
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:34:49.195231+00:00
-- url     : https://prove2.me/theorems/6ad06632-05b7-57a3-8747-c6b983f7cd7e
-- title:
--   Patience-two explicit endpoint inequality at $K=1+(1-p)\kappa$
-- statement:
--   This is the inequality `side_lc_two_step_env_rk` at the largest admissible value $K=K_1=1+r\kappa$, where it is tightest.
--
--   Let $p\in[0,1]$ and $10^{-5}<a\le e^{-p/2}$, and write $r=1-p$, $q=1-pa/2$, $\kappa=a/q$, $\dot\kappa=a(1-a)/q^2$ and $K_1=1+r\kappa$. Put $\alpha(v)=r\,(a-\kappa e^{-v\kappa})$, note $K_1-\kappa=1-p\kappa$, and let
--   $$E(v)=\big(v(1-p\kappa)\big)^2+2(1-p\kappa)\Big(\frac{va(1-v)}{2}+\frac{v^2a^2}{4}\Big).$$
--   Then
--   $$
--   0\le\int_0^1\big(1-v(1-p\kappa)\big)\alpha(v)\,dv-r(\kappa-a)\int_0^{p/2}E(v)\,dv+\int_0^1e^{-vK_1}\,c(v)\,dv,
--   $$
--   where $c(v)=(\kappa-a)(1+r\kappa v)-(\kappa-\dot\kappa)(pv+r\kappa v^2)$.
--
--   **Role.** Together with `side_lc_two_step_env_rkB` this implies `side_lc_two_step_env_rk` for every $K\in[\kappa,K_1]$: the expression is bounded below by the convex combination of the two endpoint expressions. Numerically the right-hand side divided by $a^2$ is at least about $0.051$, attained near $a=1$, $p=0$.
--
--   **Formalization Note.** The statement is the formal statement of `side_lc_two_step_env_rk` with $K$ replaced literally by $1+(1-p)\kappa$; the correction term is written as three explicit integrals.
-- source:
--   Brubach, Grammel, Ma, Srinivasan, Improved Guarantees for Offline Stochastic Matching via new Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Theorem 1 (attenuation analysis of the patience-two side probability); endpoint of side_lc_two_step_env_rk in this mission's decomposition

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem side_lc_two_step_env_rkA (a p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha0 : 1 / 100000 < a) (ha1 : a ≤ Real.exp (-(p / 2))) :
    0 ≤ (∫ v in (0 : ℝ)..1, (1 - v * ((1 + (1 - p) * (a / (1 - p * a / 2))) - a / (1 - p * a / 2))) *
          ((1 - p) * (a - a / (1 - p * a / 2) * Real.exp (-(v * (a / (1 - p * a / 2)))))))
      - (∫ v in (0 : ℝ)..(p / 2), ((v * ((1 + (1 - p) * (a / (1 - p * a / 2))) - a / (1 - p * a / 2))) ^ 2
          + 2 * ((v * a / 2 * (1 - v) + v ^ 2 * a ^ 2 / 4) * ((1 + (1 - p) * (a / (1 - p * a / 2))) - a / (1 - p * a / 2))))
        * ((1 - p) * (a / (1 - p * a / 2) - a)))
      + ((a / (1 - p * a / 2) - a) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * (1 + (1 - p) * (a / (1 - p * a / 2))))) * (1 + v * ((1 - p) * (a / (1 - p * a / 2)))))
          - (a / (1 - p * a / 2) - a * (1 - a) / (1 - p * a / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * (1 + (1 - p) * (a / (1 - p * a / 2))))) * (1 + v * ((1 - p) * (a / (1 - p * a / 2)))))
              - (1 - p) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * (1 + (1 - p) * (a / (1 - p * a / 2)))))))) := by sorry

end OfflineStochMatch.Attenuation
