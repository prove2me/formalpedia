-- Prove2me | Theorems.hex_4c.hex_35.Thm_ReputationExit_commitment_set_converges_unique_maximizer
-- name    : ReputationExit.commitment_set_converges_unique_maximizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:57:09.727512+00:00
-- url     : https://prove2.me/theorems/4c3596dc-ddae-5ec0-b769-79a8024f4791
-- title:
--   If the limit value $W$ has a unique maximizer $\hat c$, then $c^*(\varsigma)\to\hat c$ as $\varsigma\to0$
-- statement:
--   This makes precise, for a general information structure, the limiting object $c^*(0)=\limsup_{\varsigma\to0}c^*(\varsigma)$ of Luo, *Reputation in the Shadow of Exit* (Section 5.2, pp. 21–22), when the limit problem has a unique solution.
--
--   **Setting.** Let $G$ be a regime game with action bound $\bar c>0$. Its cost $\kappa$ satisfies the standing assumptions of p. 19: $\kappa$ is continuous and strictly increasing on $[0,\bar c]$, $\kappa(0)=0$ and $\kappa(\bar c)>1$. Assume the prior density $p$ and the noise density satisfy Assumption 3 (p. 20) at every noise level $\varsigma\in(0,\varsigma_1)$. Let $c^*(\varsigma)$ be the set of lower Stackelberg actions of the $\varsigma$-game on $[0,\bar c]$, and define the limit commitment value
--
--   $$
--   W(c)=\frac{S(c)\,(1-\kappa(c))}{1-S(c)},\qquad S(c)=\int_{1/(1+c)}^{\infty}p(\theta)\,d\theta .
--   $$
--
--   **Statement.** Suppose $\hat c\in[0,\bar c]$ is the unique maximizer of $W$ on $[0,\bar c]$, i.e. $W(c)<W(\hat c)$ for all $c\in[0,\bar c]$ with $c\neq\hat c$. Then:
--
--   1. $c^*(0)\subseteq\{\hat c\}$.
--   2. For every $\varepsilon>0$ there is $\varsigma_0>0$ such that
--
--   $$
--   |c-\hat c|<\varepsilon\qquad\text{for all }\varsigma\in(0,\varsigma_0)\text{ and all } c\in c^*(\varsigma).
--   $$
--
--   So the regime's optimal commitment posture converges to the solution of an explicit one-dimensional problem as signals become precise. Together with nonemptiness of $c^*(\varsigma)$ (which holds, for instance, in the normal-normal game), this gives $c^*(0)=\{\hat c\}$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, pp. 21-22 (definition of c*(0) and continuity remark); Assumption 3, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Section 5.2, pp. 21--22, under Assumption 3 (p. 20) at all small noise levels: if the limit commitment value `W(c) = S(c)(1-κ(c))/(1-S(c))`, `S(c) = P(θ ≥ 1/(1+c))`, has a unique maximizer `ĉ` on `[0, c̄]`, then c*(0) ⊆ {ĉ} and the lower Stackelberg sets c*(ς) converge to ĉ uniformly as ς → 0. -/
theorem commitment_set_converges_unique_maximizer (G : RegimeGame) (hκ : G.CostStanding) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς)
    (chat : ℝ)
    (hmax : ∀ c ∈ Set.Icc 0 G.cmax, c ≠ chat →
      (∫ θ in Set.Ici (1 / (1 + c)), G.p θ) * (1 - G.kappa c) /
          (1 - ∫ θ in Set.Ici (1 / (1 + c)), G.p θ) <
        (∫ θ in Set.Ici (1 / (1 + chat)), G.p θ) * (1 - G.kappa chat) /
          (1 - ∫ θ in Set.Ici (1 / (1 + chat)), G.p θ))
    (hchat : chat ∈ Set.Icc 0 G.cmax) :
    G.cstarZero ⊆ {chat} ∧
      ∀ ε > 0, ∃ ς0 > 0, ∀ ς ∈ Set.Ioo 0 ς0, ∀ c ∈ G.commitmentSet ς, |c - chat| < ε := by sorry

end ReputationExit
