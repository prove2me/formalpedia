-- Prove2me | Theorems.hex_6b.hex_26.Thm_ReputationExit_cstar_zero_deters_small_variance
-- name    : ReputationExit.cstar_zero_deters_small_variance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:11:59.905333+00:00
-- url     : https://prove2.me/theorems/6b26e3b5-7772-577d-a83e-39e7f860af73
-- title:
--   For small prior variance, every $c^*\in c^*(0)$ deters at the mean when some affordable cost does
-- statement:
--   This complements Theorem 2 of Luo, *Reputation in the Shadow of Exit* (p. 22). Theorem 2 distinguishes two cases for the commitment action $c^*\in c^*(0)$: case (1), $\frac1{1+c^*}<\mu$, in which the regime survives with high probability, and case (2), $\frac1{1+c^*}>\mu$, in which it is overthrown with high probability. The source motivates this with the remark that "the regime can only successfully deter rebellion if and only if they are, on average, able to deter rebellion at the risk-dominant level". The result below shows that the regime's own optimal choice settles which case occurs.
--
--   **Setting.** Consider the regime-change game with action bound $\bar c>0$ and cost $\kappa$ (continuous and strictly increasing on $[0,\bar c]$, $\kappa(0)=0$, $\kappa(\bar c)>1$). Assumption 3 holds at every noise level $\varsigma\in(0,\varsigma_1)$, and the strength $\theta$ has mean $\mu$ and finite variance $\operatorname{var}(\theta)=\int(\theta-\mu)^2p(\theta)\,d\theta$.
--
--   **Statement.** Suppose some cost $c_1\in[0,\bar c]$ is both affordable and deterring at the mean:
--   $$\kappa(c_1)<1,\qquad \frac1{1+c_1}<\mu .$$
--   If the prior is concentrated enough, in the sense that
--   $$\operatorname{var}(\theta)<\Big(\mu-\frac1{1+c_1}\Big)^2\,\frac{1-\kappa(c_1)}{2-\kappa(c_1)},$$
--   then every limit commitment action $c^*\in c^*(0)$ satisfies
--   $$\frac1{1+c^*}<\mu,$$
--   so it falls in case (1) of Theorem 2.
--
--   Consequently, when the variance is small, case (2) of Theorem 2 can only arise when no affordable cost deters at the mean. The dichotomy of Theorem 2 is thus decided by the primitives: whether the cost $\bar c_1$ with $\kappa(\bar c_1)=1$ satisfies $\frac1{1+\bar c_1}<\mu$.
--
--   **Formalization Note** `G.cstarZero` is the platform's limsup set $c^*(0)$, and `G.variance` is $\int(\theta-\mu)^2p(\theta)\,d\theta$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, Theorem 2 and the discussion following it, p. 22; definition of c*(0), p. 21

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Complement to Luo, arXiv:2404.18884v8, Theorem 2, p. 22: if some affordable cost `c1` (κ(c1) < 1) is deterring at the mean (1/(1+c1) < μ), then for small prior variance every limit commitment action `c* ∈ c*(0)` falls in case (1) of Theorem 2, 1/(1+c*) < μ. -/
theorem cstar_zero_deters_small_variance (G : RegimeGame) (hκ : G.CostStanding) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ))
    (c1 : ℝ) (hc1 : c1 ∈ Set.Icc 0 G.cmax) (hc1μ : 1 / (1 + c1) < G.mu)
    (hκ1 : G.kappa c1 < 1)
    (hsmall : G.variance < (G.mu - 1 / (1 + c1)) ^ 2 * (1 - G.kappa c1) / (2 - G.kappa c1)) :
    ∀ c ∈ G.cstarZero, 1 / (1 + c) < G.mu := by sorry

end ReputationExit
