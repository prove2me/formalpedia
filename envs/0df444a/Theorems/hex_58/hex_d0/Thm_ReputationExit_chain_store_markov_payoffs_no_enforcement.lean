-- Prove2me | Theorems.hex_58.hex_d0.Thm_ReputationExit_chain_store_markov_payoffs_no_enforcement
-- name    : ReputationExit.chain_store_markov_payoffs_no_enforcement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:26:19.231603+00:00
-- url     : https://prove2.me/theorems/58d0a8bf-6c40-56e0-817d-e2c8f85b8778
-- title:
--   Chain store, $\varepsilon>1-\frac{2-\eta}K$: Markov payoffs lie between $\frac{2\varepsilon}{1-\varepsilon}$ and $\frac{2-\eta}{1-\varepsilon}$
-- statement:
--   When Fight cannot be enforced even against staying out, the Markov equilibrium payoffs of the undiscounted chain store are pinned down explicitly. Reputation is worth at most a single period of deterred entry (Luo, *Reputation in the Shadow of Exit*, proof of Theorem 1 (converse), third case, pp. 33–34, applied to the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon\in(0,1)$, $\eta>0$ and $1-\eta\ge\frac23$. Here $K=\frac{(1-\eta)(2-\delta)}{\eta}$. There is no discounting, and the commitment type always fights. For a prior $p\in(0,1)$ on the rational type, $\mathcal M(p)$ is the set of rational-type payoffs of Markov perfect equilibria.
--
--   **Statement.** Suppose $1-\frac{2-\eta}{K}<\varepsilon<1$. Then for every $p\in(0,1)$:
--
--   1. every $v\in\mathcal M(p)$ lies in the closed interval with endpoints
--   $$
--   \frac{2\varepsilon}{1-\varepsilon}\qquad\text{and}\qquad\frac{2-\eta}{1-\varepsilon};
--   $$
--   2. if $p<\frac12$, every $v\in\mathcal M(p)$ equals
--   $$
--   \frac{2-\eta}{1-\varepsilon}.
--   $$
--
--   The first endpoint is the static payoff from accommodating forever. The second is the payoff from accommodating once while entrants stay out, and then accommodating forever, which is what a rational incumbent earns by spending its reputation in a single period. The hypothesis $\varepsilon>1-\frac{2-\eta}K$ says exactly that this one-shot deviation beats fighting forever, $\frac{2-\eta}{1-\varepsilon}>K$. In that case reputation buys at most one period of deterrence. When the commitment type is more likely than not ($p<\frac12$), the first entrant stays out, and the rational type collects exactly that one period.
--
--   **Formalization Note.** `markovPayoffs (fight δ ε η) 1 p` is $\mathcal M(p)$. `Set.uIcc a b` is the closed interval between $a$ and $b$ in either order: here $\frac{2\varepsilon}{1-\varepsilon}\le\frac{2-\eta}{1-\varepsilon}$ if and only if $2\varepsilon\le2-\eta$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 1 (converse), p. 15, and its proof, third case, pp. 33-34; Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), third case, pp. 33-34, applied to the undiscounted chain-store game of Section 4 (Tables 1-2, p. 18): if 1 - (2-η)/K < ε < 1, then at every prior p ∈ (0,1) each Markov equilibrium payoff with commitment action Fight lies between 2ε/(1-ε) and (2-η)/(1-ε), and equals (2-η)/(1-ε) when p < 1/2. -/
theorem chain_store_markov_payoffs_no_enforcement (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hfail : 1 - (2 - η) / K δ η < ε)
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p ⊆
        Set.uIcc (2 * ε / (1 - ε)) ((2 - η) / (1 - ε)) ∧
      (p < 1 / 2 → (game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p ⊆
        {(2 - η) / (1 - ε)}) := by sorry

end ReputationExit
