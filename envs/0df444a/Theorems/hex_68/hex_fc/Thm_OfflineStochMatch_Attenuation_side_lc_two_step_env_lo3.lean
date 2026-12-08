-- Prove2me | Theorems.hex_68.hex_fc.Thm_OfflineStochMatch_Attenuation_side_lc_two_step_env_lo3
-- name    : OfflineStochMatch.Attenuation.side_lc_two_step_env_lo3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-08T20:20:25.069486+00:00
-- url     : https://prove2.me/theorems/68fcb9fa-53a0-5987-99cf-f33174abb2a7
-- title:
--   Patience-two envelope inequality: endpoints $R\in\{K-1,1,K-p\kappa\}$
-- statement:
--   This is `side_lc_two_step_env_lo` restricted to the three endpoints $R=K-1$, $R=1$, $R=K-p\kappa$; the fourth endpoint $R=r\kappa$ is reduced to the explicit inequality `side_lc_two_step_env_rk`.
--
--   Let $p\in[0,1]$ and $10^{-5}<a\le e^{-p/2}$, and write $r=1-p$, $q=1-pa/2$, $\kappa=a/q$, $\dot\kappa=a(1-a)/q^2$ and $J_k=\int_0^1v^ke^{-vK}\,dv$. Assume $r\kappa\le R\le 1$, $R+p\kappa\le K$, $K-R\le 1$, and that $R$ is one of $K-1$, $1$, $K-p\kappa$. With $\mathcal E_1$ the coupled branch `stepEnvB1` of the envelope integrand, the claim is
--   $$
--   0\le\int_0^1\mathcal E_1(a,p,K,R,v)\,dv+(\kappa-a)\,(J_0+RJ_1)-(\kappa-\dot\kappa)\big(J_1+RJ_2-rJ_1\big).
--   $$
--
--   **Role.** This holds the tight part of the patience-two step lemma. Numerically the right-hand side divided by $a^2$ has minimum about $0.0050$ at $R=K-1$, $0.0017$ at $R=1$ and $0.0025$ at $R=K-p\kappa$. The tightest configuration lies on the boundary $a=e^{-p/2}$ with $K=\kappa+a$.
--
--   **Formalization Note.** The correction terms are written with explicit integrals instead of $J_k$.
-- source:
--   Brubach, Grammel, Ma, Srinivasan, Improved Guarantees for Offline Stochastic Matching via new Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Theorem 1 (attenuation analysis of the patience-two side probability); endpoint R = (1-p)kappa of side_lc_two_step_env_lo in this mission's decomposition

import Mathlib
import Definitions.hex_f7.hex_1e.Def_stepEnvBranches

namespace OfflineStochMatch.Attenuation

theorem side_lc_two_step_env_lo3 (a p K R : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha0 : 1 / 100000 < a) (ha1 : a ≤ Real.exp (-(p / 2)))
    (hRr : (1 - p) * (a / (1 - p * a / 2)) ≤ R) (hKR : R + p * (a / (1 - p * a / 2)) ≤ K)
    (hbud : K - R ≤ 1) (hR1 : R ≤ 1)
    (hend : R = K - 1 ∨ R = 1 ∨
      R + p * (a / (1 - p * a / 2)) = K) :
    0 ≤ (∫ v in (0 : ℝ)..1, stepEnvB1 a p K R v)
      + ((a / (1 - p * a / 2) - a) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * R))
          - (a / (1 - p * a / 2) - a * (1 - a) / (1 - p * a / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * R))
              - (1 - p) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by sorry

end OfflineStochMatch.Attenuation
