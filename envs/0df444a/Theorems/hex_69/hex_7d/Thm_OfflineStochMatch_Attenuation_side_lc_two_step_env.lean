-- Prove2me | Theorems.hex_69.hex_7d.Thm_OfflineStochMatch_Attenuation_side_lc_two_step_env
-- name    : OfflineStochMatch.Attenuation.side_lc_two_step_env
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-08T19:24:01.617587+00:00
-- url     : https://prove2.me/theorems/697dce89-8225-5f41-b99b-c0a2446454c4
-- title:
--   Patience-two step lemma: four-parameter envelope inequality
-- statement:
--   This is the **four-parameter envelope inequality** to which the hard case ($a_f>10^{-5}$) of the patience-two step lemma `side_lc_two_step_ibp_big` reduces.
--
--   **Parameters.** Let $p\in[0,1]$ and $10^{-5}<a\le e^{-p/2}$ (the largest edge), and let $K,R$ be real numbers. Write
--   $$r=1-p,\qquad q=1-\frac{pa}{2},\qquad \kappa=\frac{a}{q},\qquad \dot\kappa=\frac{a(1-a)}{q^2},$$
--   and put $c=1$ if $R\le1$ and $c=1/R$ otherwise, and $\Theta=cR$. Assume
--   1. $r\kappa\le R$ (the rest of the configuration has nonnegative $r$-mass);
--   2. $R+p\kappa\le K$ (the rest has at least as much total mass as $r$-mass);
--   3. the budget condition $K-R+(1-c)R\le 1$;
--   4. $R\le 3/2$.
--
--   With $J_k=\int_0^1 v^k e^{-vK}\,dv$ and $\mathcal E(v)$ the envelope integrand `stepEnvIntegrand` $(a,p,K,R,v)$, the claim is
--   $$
--   0\le\int_0^1\mathcal E(v)\,dv+(\kappa-a)(J_0+\Theta J_1)-(\kappa-\dot\kappa)\big(J_1+\Theta J_2-c\,rJ_1\big)+(1-c)\,r\kappa\,J_0 .
--   $$
--
--   **Role.** The function $\mathcal E$ lies below the true integrand of the step lemma for every configuration whose largest edge is $(a,p)$ and whose totals are $K,R$. It uses explicit log-concavity bounds on the rest's survival function and bounds on its hazard ratio. So this inequality implies `side_lc_two_step_ibp_big`, and it involves only the four real parameters $(a,p,K,R)$. Numerically, the right-hand side divided by $a^2$ has minimum about $0.003$, attained near $a\approx0.55$, $p\approx0.31$, $R\approx1$.
--
--   **Formalization Note.** The correction terms are written with explicit integrals $\int_0^1e^{-vK}(1+v\Theta)\,dv$ etc. instead of $J_k$.
-- source:
--   Brubach, Grammel, Ma, Srinivasan, Improved Guarantees for Offline Stochastic Matching via new Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Theorem 1 (attenuation analysis of the patience-two side probability); envelope reduction of side_lc_two_step_ibp_big in this mission's decomposition

import Mathlib
import Definitions.hex_3f.hex_55.Def_stepEnvIntegrand

namespace OfflineStochMatch.Attenuation

theorem side_lc_two_step_env (a p K R c Θ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha0 : 1 / 100000 < a) (ha1 : a ≤ Real.exp (-(p / 2)))
    (hRr : (1 - p) * (a / (1 - p * a / 2)) ≤ R) (hKR : R + p * (a / (1 - p * a / 2)) ≤ K)
    (hc : c = if R ≤ 1 then 1 else 1 / R) (hΘ : Θ = c * R)
    (hbud : K - R + (1 - c) * R ≤ 1) (hRlow : R ≤ 3 / 2) :
    0 ≤ (∫ v in (0 : ℝ)..1, stepEnvIntegrand a p K R v)
      + ((a / (1 - p * a / 2) - a) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a / (1 - p * a / 2) - a * (1 - a) / (1 - p * a / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)))))
      + (1 - c) * (1 - p) * (a / (1 - p * a / 2)) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K))) := by sorry

end OfflineStochMatch.Attenuation
