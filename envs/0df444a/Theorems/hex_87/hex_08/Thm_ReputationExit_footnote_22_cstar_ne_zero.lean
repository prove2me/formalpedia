-- Prove2me | Theorems.hex_87.hex_08.Thm_ReputationExit_footnote_22_cstar_ne_zero
-- name    : ReputationExit.footnote_22_cstar_ne_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:41:16.911361+00:00
-- url     : https://prove2.me/theorems/87087f64-99cb-51f0-83ec-6419549e3dfb
-- title:
--   Footnote 22: if $\kappa'(0)=0$, then $c^*(0)$ is bounded away from $0$
-- statement:
--   This is footnote 22 of Luo, *Reputation in the Shadow of Exit* (p. 22), which justifies the standing assumption $c^*\neq0$ of Theorem 2: "This assumption can be derived by putting mild regularity conditions on $\kappa$, for example that $\kappa'(0)=0$."
--
--   **Setting.** Consider the regime-change game with action bound $\bar c>0$, cost $\kappa$, strength density $p$ and noise density $q$. The cost satisfies the standing assumptions of p. 19: $\kappa$ is continuous and strictly increasing on $[0,\bar c]$, $\kappa(0)=0$ and $\kappa(\bar c)>1$. For each noise level $\varsigma$, $c^*(\varsigma)\subseteq[0,\bar c]$ is the set of lower Stackelberg actions of the $\varsigma$-game. These are the maximizers of
--   $$
--   c\;\mapsto\;\min_{\alpha\in N(c)}\frac{f(\alpha)\,(1-\kappa(c))}{1-f(\alpha)},
--   $$
--   where $N(c)$ is the dissidents' Nash set and $f(\alpha)$ the survival probability. The limit set $c^*(0)=\limsup_{\varsigma\to0}c^*(\varsigma)$ is the set of subsequential limits of selections.
--
--   **Statement.** Suppose that $\kappa$ is differentiable at $0$ with
--   $$\kappa'(0)=0,$$
--   and that Assumption 3 holds at every noise level $\varsigma\in(0,\varsigma_1)$ for some $\varsigma_1>0$. Then there is $r>0$ with
--   $$
--   c\ \ge\ r\qquad\text{for every } c\in c^*(0).
--   $$
--   In particular every $c^*\in c^*(0)$ satisfies $c^*\neq0$.
--
--   This turns the footnote's remark into a theorem about the limit set $c^*(0)$ that Theorem 2 is stated for. The assumption $c^*\neq0$ made "by fiat" in Theorem 2 is then automatic for every smooth cost with zero marginal cost at $0$.
--
--   **Formalization Note** `G.CostStanding` bundles the standing assumptions on $\kappa$, and `G.cstarZero` is the limsup set $c^*(0)$ defined on the platform.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, footnote 22, p. 22 (with the definition of c*(0) on p. 21)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, footnote 22, p. 22: "This assumption [c* ≠ 0] can be derived by putting mild regularity conditions on κ, for example that κ'(0) = 0." If κ'(0) = 0 and Assumption 3 holds at all small noise levels, every element of c*(0) is nonzero, indeed bounded away from 0. -/
theorem footnote_22_cstar_ne_zero (G : RegimeGame) (hκ : G.CostStanding)
    (hκ' : HasDerivAt G.kappa 0 0) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς) :
    (∀ c ∈ G.cstarZero, c ≠ 0) ∧ ∃ r > 0, ∀ c ∈ G.cstarZero, r ≤ c := by sorry

end ReputationExit
