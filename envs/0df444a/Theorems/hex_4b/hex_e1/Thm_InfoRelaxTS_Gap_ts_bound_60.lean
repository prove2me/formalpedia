-- Prove2me | Theorems.hex_4b.hex_e1.Thm_InfoRelaxTS_Gap_ts_bound_60
-- name    : InfoRelaxTS.Gap.ts_bound_60
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:10:03.579186+00:00
-- url     : https://prove2.me/theorems/4be151ef-4f75-5d61-898f-666b4b37e8c4
-- title:
--   Theorem 3, bound (60): Bayesian regret of Thompson sampling $\le 2\sqrt L\,[1/\sqrt\nu+\sqrt{2\log T}(K/\sqrt\nu+2\sqrt{KT})]$
-- statement:
--   This is the bound (60) of Theorem 3 of Min, Maglaras and Moallemi: an explicit finite-horizon Bayesian regret bound for Thompson sampling in a conjugate natural-exponential-family bandit.
--
--   There are $K\ge1$ arms. Arm $a$ has an unknown parameter $\theta_a\in\mathbb R$ and, given $\theta_a$, i.i.d. rewards with law $h_a(dr)\exp(\theta_a r-A_a(\theta_a))$, where the log-partition function satisfies $\int e^{\theta r}h_a(dr)=e^{A_a(\theta)}$ for all $\theta$. The prior of $\theta_a$ is the conjugate law with belief $(\xi_a,\nu)$, proportional to $e^{\xi_a\theta-\nu A_a(\theta)}\,d\theta$, and it is assumed proper (so $\nu>0$); arms are independent. Suppose every $A_a$ is $C^2$ and $L$-smooth, $A_a''\le L$ on $\mathbb R$. Write $\mu_a(\theta_a)$ for the conditional mean reward, $W^{\rm TS}(T,y)=\mathbb E_y[T\max_a\mu_a(\theta_a)]$ for the TS performance bound (29), and $V(\pi^{\rm TS},T,y)$ for the expected total reward of Thompson sampling (Algorithm 2) with any measurable argmax tie-breaking rule, computed by the belief recursion of the outer loop. Then for every horizon $T\ge2$,
--
--   $$
--   W^{\rm TS}(T,y)-V(\pi^{\rm TS},T,y)\le2\sqrt L\Big[\frac1{\sqrt\nu}+\sqrt{2\log T}\Big(\frac K{\sqrt\nu}+2\sqrt{KT}\Big)\Big].
--   $$
--
--   Since $W^{\rm TS}-V(\pi^{\rm TS})$ is the Bayesian regret of Thompson sampling, this is an $O(\sqrt{KT\log T})$ Bayesian regret bound that applies to unbounded rewards such as Gaussian ones; it is the first of the three suboptimality-gap bounds of Theorem 3 and the companion statement of the mission goal.
--
--   **Formalization Note** The policy is a map from (remaining horizon, current belief) to a law on arms, so it cannot see the true parameter; $V$ is the recursion (7) with the predictive law and the conjugate update (13). The standing integrability assumption (3) is not needed for this bound.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Theorem 3, eq. (60), p. 27; proof in Appendix D.4.4, pp. 70-72, eqs. (253)-(262)

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem ts_bound_60 {K : ℕ} [NeZero K] (M : NEFModel K) (L ν : ℝ) (ξ : Fin K → ℝ) (T : ℕ)
    (sel : (Fin K → ℝ) → Fin K)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (hprior : ∀ a, IsProperPrior M a (ξ a, ν))
    (hsel : IsArgmaxSel sel) (hsel_meas : Measurable sel) (hT : 2 ≤ T) :
    WTS M T (fun a => (ξ a, ν)) - V M (tsPol M sel) T (fun a => (ξ a, ν)) ≤
        2 * Real.sqrt L * (1 / Real.sqrt ν + Real.sqrt (2 * Real.log T) *
          ((K : ℝ) / Real.sqrt ν + 2 * Real.sqrt ((K : ℝ) * T))) := by sorry

end InfoRelaxTS.Gap
