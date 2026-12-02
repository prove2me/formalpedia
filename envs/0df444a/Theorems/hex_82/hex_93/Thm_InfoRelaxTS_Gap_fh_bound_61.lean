-- Prove2me | Theorems.hex_82.hex_93.Thm_InfoRelaxTS_Gap_fh_bound_61
-- name    : InfoRelaxTS.Gap.fh_bound_61
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:01:17.884915+00:00
-- url     : https://prove2.me/theorems/8293e083-4785-52ea-83f6-c192003d1a93
-- title:
--   Theorem 3, bound (61): suboptimality gap of IRS.FH $\le 2\sqrt L\,[1/\sqrt\nu+\sqrt{2\log T}(K/\sqrt\nu+2\sqrt{KT}-\tfrac13\sqrt{T/K})]$
-- statement:
--   This is the bound (61) of Theorem 3 of Min, Maglaras and Moallemi: an explicit finite-horizon bound on the suboptimality gap of the IRS.FH policy (Thompson sampling with the full-horizon information-relaxation penalty) in a conjugate natural-exponential-family bandit.
--
--   There are $K\ge1$ arms. Arm $a$ has an unknown parameter $\theta_a\in\mathbb R$ and, given $\theta_a$, i.i.d. rewards with law $h_a(dr)\exp(\theta_a r-A_a(\theta_a))$, where $\int e^{\theta r}h_a(dr)=e^{A_a(\theta)}$ for all $\theta$. The prior of $\theta_a$ is the conjugate law with belief $(\xi_a,\nu)$, proportional to $e^{\xi_a\theta-\nu A_a(\theta)}\,d\theta$, assumed proper; arms are independent. Suppose every $A_a$ is $C^2$ with $A_a''\le L$ on $\mathbb R$. Write $\hat\mu_{a,n}$ for the posterior mean of arm $a$ after $n$ further pulls of that arm, $W^{\rm FH}(T,y)$ for the IRS.FH performance bound (the expected value of $\sum_{t}$ of the best penalized inner problem, which equals $\mathbb E_y[T\max_a\hat\mu_{a,T-1}]$), and $V(\pi^{\rm FH},T,y)$ for the expected total reward of the IRS.FH policy (Algorithm 3 with $z^{\rm FH}$: at remaining horizon $n$, sample the outcomes and play the arm maximizing $\hat\mu_{a,n-1}$, with a measurable argmax tie-breaking rule), computed by the belief recursion of the outer loop. Then for every horizon $T\ge2$,
--
--   $$
--   W^{\rm FH}(T,y)-V(\pi^{\rm FH},T,y)\le2\sqrt L\Big[\frac1{\sqrt\nu}+\sqrt{2\log T}\Big(\frac K{\sqrt\nu}+2\sqrt{KT}-\frac13\sqrt{\frac TK}\Big)\Big].
--   $$
--
--   This is the second of the three suboptimality-gap bounds of Theorem 3; together with (60) and (62) it constitutes the mission goal. It shows that IRS.FH has an $O(\sqrt{KT\log T})$ gap to its own performance bound, slightly better than Thompson sampling.
--
--   **Formalization Note** The policy is a map from (remaining horizon, current belief) to a law on arms, so it cannot see the true parameter; $V$ is the recursion (7) with the predictive law and the conjugate update (13). The statement is exactly the second conjunct of the platform's `InfoRelaxTS.Gap.theorem_3`.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Theorem 3, eq. (61), p. 27; proof in Appendix D.4.4, part (2), eqs. (263)-(277)

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem fh_bound_61 {K : ℕ} [NeZero K] (M : NEFModel K) (L ν : ℝ) (ξ : Fin K → ℝ) (T : ℕ)
    (sel : (Fin K → ℝ) → Fin K)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (hprior : ∀ a, IsProperPrior M a (ξ a, ν))
    (hsel : IsArgmaxSel sel) (hsel_meas : Measurable sel) (hT : 2 ≤ T) :
    WFH M T (fun a => (ξ a, ν)) - V M (fhPol M sel) T (fun a => (ξ a, ν)) ≤
      2 * Real.sqrt L * (1 / Real.sqrt ν + Real.sqrt (2 * Real.log T) *
        ((K : ℝ) / Real.sqrt ν + 2 * Real.sqrt ((K : ℝ) * T)
          - (1 / 3) * Real.sqrt ((T : ℝ) / K))) := by sorry

end InfoRelaxTS.Gap
