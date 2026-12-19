-- Prove2me | Theorems.hex_5d.hex_33.Thm_ReputationExit_commitment_set_nonempty_regular
-- name    : ReputationExit.commitment_set_nonempty_regular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:06:54.908749+00:00
-- url     : https://prove2.me/theorems/5d338f44-f3a7-51eb-9823-7c47113a0a1a
-- title:
--   Lower Stackelberg actions exist at small noise for regular priors, so $c^*(0)\neq\emptyset$
-- statement:
--   This proves the existence claim on p. 21 of Luo, *Reputation in the Shadow of Exit*: "That $c^*(0)$ is nonempty follows from a compactness argument, noting $c^*(\varsigma)$ is well-defined and nonempty for each $\varsigma$ and hence so must $c^*(0)$." It covers every regular prior, not only the normal one.
--
--   **Setting.** Consider the regime-change game with action bound $\bar c>0$, strength density $p$ and noise density $q$. The cost $\kappa$ is continuous and strictly increasing on $[0,\bar c]$, with $\kappa(0)=0$, $\kappa(\bar c)>1$ and $\kappa'(0)=0$. Assume:
--
--   1. $p$ is Lipschitz on $\mathbb R$, and $\log p$ is strictly differentiable at every $\theta\in(0,1)$;
--   2. Assumption 3 holds at every noise level $\varsigma\in(0,\varsigma_1)$;
--   3. $\theta\mapsto(\theta-\mu)^2p(\theta)$ is integrable.
--
--   For a noise level $\varsigma$, $c^*(\varsigma)\subseteq[0,\bar c]$ is the set of lower Stackelberg actions, i.e. the maximizers of $V_\varsigma(c)=\min_{\alpha\in N(c)}\frac{f(\alpha)(1-\kappa(c))}{1-f(\alpha)}$.
--
--   **Statement.**
--
--   1. There is $\varsigma_0>0$ such that $c^*(\varsigma)\neq\emptyset$ for every $\varsigma\in(0,\varsigma_0)$.
--   2. Consequently $c^*(0)=\limsup_{\varsigma\to0}c^*(\varsigma)$ is nonempty.
--
--   **Formalization Note** `G.commitmentSet ς` is $c^*(\varsigma)$ for the game on $C=[0,\bar c]$ at discount $\delta=1$, and `G.cstarZero` is the limsup set $c^*(0)$. Condition 1 is the hypothesis of the platform's regular-prior version of Proposition 5.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, p. 21 (definition and nonemptiness of c*(0)); footnote 22, p. 22

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, p. 21: "c*(ς) is well-defined and nonempty for each ς and hence so must c*(0)", for a Lipschitz prior density with `log p` strictly differentiable on (0,1), a cost with κ'(0) = 0 (footnote 22), and Assumption 3 at all small noise levels. -/
theorem commitment_set_nonempty_regular (G : RegimeGame) (hκG : G.CostStanding) (hκ' : HasDerivAt G.kappa 0 0)
    (hLip : ∃ Lp : ℝ, ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hdiff : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b, HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θ)
    (ς1 : ℝ) (hς1 : 0 < ς1) (hA3 : ∀ ς ∈ Set.Ioo (0 : ℝ) ς1, G.Assumption3 ς)
    (hvar : Integrable (fun θ => (θ - G.mu) ^ 2 * G.p θ)) :
    (∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (G.commitmentSet ς).Nonempty) ∧
      G.cstarZero.Nonempty := by sorry

end ReputationExit
