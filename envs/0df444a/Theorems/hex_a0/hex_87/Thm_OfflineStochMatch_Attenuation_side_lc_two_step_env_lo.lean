-- Prove2me | Theorems.hex_a0.hex_87.Thm_OfflineStochMatch_Attenuation_side_lc_two_step_env_lo
-- name    : OfflineStochMatch.Attenuation.side_lc_two_step_env_lo
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-08T20:04:50.805577+00:00
-- url     : https://prove2.me/theorems/a0874b8e-98c7-5b48-b4d5-d65334fe769a
-- title:
--   Patience-two envelope inequality: endpoints for $R\le1$
-- statement:
--   This is the **under-loaded endpoint case** ($R\le1$) of the four-parameter envelope inequality `side_lc_two_step_env`, with the envelope integrand replaced by its coupled branch $\mathcal E_1$ (`stepEnvB1`).
--
--   Let $p\in[0,1]$ and $10^{-5}<a\le e^{-p/2}$, and write $r=1-p$, $q=1-pa/2$, $\kappa=a/q$, $\dot\kappa=a(1-a)/q^2$ and $J_k=\int_0^1v^ke^{-vK}\,dv$. Assume
--   1. $r\kappa\le R\le 1$, $R+p\kappa\le K$ and $K-R\le 1$;
--   2. $R$ is an endpoint of the admissible range, i.e. one of $R=r\kappa$, $R=K-1$, $R=1$, $R=K-p\kappa$.
--
--   Then
--   $$
--   0\le\int_0^1\mathcal E_1(a,p,K,R,v)\,dv+(\kappa-a)\,(J_0+RJ_1)-(\kappa-\dot\kappa)\big(J_1+RJ_2-rJ_1\big).
--   $$
--
--   **Role.** For $R\le1$ we have $c=1$ and $\Theta=R$. The left side is then concave in $R$: $\mathcal E_1$ is a minimum of two functions affine in $R$, and the correction terms are affine in $R$. So it suffices to check the endpoints of the admissible interval $[\max\{r\kappa,K-1\},\ \min\{1,K-p\kappa\}]$. Numerically the right-hand side divided by $a^2$ is at least about $0.0017$.
--
--   **Formalization Note.** The correction terms are written with explicit integrals instead of $J_k$.
-- source:
--   Brubach, Grammel, Ma, Srinivasan, Improved Guarantees for Offline Stochastic Matching via new Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Theorem 1 (attenuation analysis of the patience-two side probability); concavity-in-R reduction of side_lc_two_step_env in this mission's decomposition

import Mathlib
import Definitions.hex_f7.hex_1e.Def_stepEnvBranches

namespace OfflineStochMatch.Attenuation

theorem side_lc_two_step_env_lo (a p K R : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha0 : 1 / 100000 < a) (ha1 : a ≤ Real.exp (-(p / 2)))
    (hRr : (1 - p) * (a / (1 - p * a / 2)) ≤ R) (hKR : R + p * (a / (1 - p * a / 2)) ≤ K)
    (hbud : K - R ≤ 1) (hR1 : R ≤ 1)
    (hend : R = (1 - p) * (a / (1 - p * a / 2)) ∨ R = K - 1 ∨ R = 1 ∨
      R + p * (a / (1 - p * a / 2)) = K) :
    0 ≤ (∫ v in (0 : ℝ)..1, stepEnvB1 a p K R v)
      + ((a / (1 - p * a / 2) - a) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * R))
          - (a / (1 - p * a / 2) - a * (1 - a) / (1 - p * a / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * R))
              - (1 - p) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by sorry

end OfflineStochMatch.Attenuation
