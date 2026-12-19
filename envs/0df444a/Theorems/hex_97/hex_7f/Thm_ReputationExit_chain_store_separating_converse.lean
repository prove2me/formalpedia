-- Prove2me | Theorems.hex_97.hex_7f.Thm_ReputationExit_chain_store_separating_converse
-- name    : ReputationExit.chain_store_separating_converse
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:21:59.083044+00:00
-- url     : https://prove2.me/theorems/977f0710-8976-5836-95cf-20354532b3d6
-- title:
--   Chain store, $\bar\varepsilon<\varepsilon<\varepsilon_s$, $\varepsilon\le1-\frac{2-\eta}K$: Markov payoffs stay uniformly below $K$
-- statement:
--   Above the threshold $\bar\varepsilon$, the undiscounted chain-store incumbent can lose a uniform amount relative to its commitment payoff $K$, even when the prior probability of the commitment type is tiny (Luo, *Reputation in the Shadow of Exit*, proof of Theorem 1 (converse), first case, p. 32, applied to the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon>0$, $\eta>0$ and $1-\eta\ge\frac23$. Here
--   $$
--   K=\frac{(1-\eta)(2-\delta)}{\eta}
--   $$
--   is the value of fighting forever while entrants stay out. The thresholds are $\bar\varepsilon=1-\frac2K$ and $\varepsilon_s$, below which $\frac{2\varepsilon}{1-\varepsilon}<K$. There is no discounting, and the commitment type always fights. For a prior $p$ on the rational type, $\mathcal M(p)$ is the set of rational-type payoffs of Markov perfect equilibria and $\underline U^M(p)=\inf\mathcal M(p)$.
--
--   **Statement.** Suppose
--   $$
--   \bar\varepsilon<\varepsilon<\varepsilon_s
--   \qquad\text{and}\qquad
--   \varepsilon\le 1-\frac{2-\eta}{K}.
--   $$
--   Then there is $e>0$ such that, for every prior $p<1$ close enough to $1$, $\mathcal M(p)\neq\varnothing$ and
--   $$
--   \underline U^M(p)\le K-e .
--   $$
--
--   Three conditions identify the separating case of the converse:
--
--   1. $\varepsilon>\bar\varepsilon$ means that, against entry, accommodating forever beats fighting once and then earning $K$.
--   2. $\varepsilon\le 1-\frac{2-\eta}K$ means that Fight is (weakly) enforceable when entrants stay out.
--   3. $\varepsilon<\varepsilon_s$ means that the static payoff $\frac{2\varepsilon}{1-\varepsilon}$ lies strictly below $K$.
--
--   The result is the undiscounted counterpart of the discounted chain-store converse, and it shows that the bound $\bar\varepsilon$ in Theorem 1 cannot be relaxed.
--
--   **Formalization Note.** `markovPayoffs (fight δ ε η) 1 p` is the set $\mathcal M(p)$ and `lowerMarkov (fight δ ε η) 1 p` is its infimum. The limit $p\to1^-$ is the filter `𝓝[<] 1`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 1 (converse), p. 15, and its proof, first case, p. 32; Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore Filter Topology

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), first case, p. 32, applied to the undiscounted chain-store game of Section 4 (Tables 1-2, p. 18): if 1 - 2/K < ε < εs and ε ≤ 1 - (2-η)/K, then Fight is not enforceable against entry, and there is e > 0 such that for every prior p close enough to 1 Markov equilibria with commitment action Fight exist and the lowest Markov payoff is at most K - e. -/
theorem chain_store_separating_converse (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : epsilonBar δ η < ε) (hεs : ε < epsilonS δ η)
    (hout : ε ≤ 1 - (2 - η) / K δ η) :
    ∃ e > 0, ∀ᶠ p in 𝓝[<] (1 : ℝ),
      ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p).Nonempty ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p ≤ K δ η - e := by sorry

end ReputationExit
