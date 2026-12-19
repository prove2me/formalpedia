-- Prove2me | Theorems.hex_bf.hex_e3.Thm_ReputationExit_chain_store_markov_reputation_premium
-- name    : ReputationExit.chain_store_markov_reputation_premium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:56:24.879854+00:00
-- url     : https://prove2.me/theorems/bfe3d2af-4788-5b53-b8b8-dd1a3a8cc1b3
-- title:
--   Chain store: $\overline U^M(1)=\frac{2\varepsilon}{1-\varepsilon}<K=\underline U^M(p)$ for every prior $p\in(0,1)$ when $\varepsilon<\bar\varepsilon$
-- statement:
--   In the undiscounted chain-store game, any positive probability of a committed type raises the incumbent's worst Markov payoff to the full Stackelberg payoff $K$, strictly above its best Markov payoff without reputation (Luo, *Reputation in the Shadow of Exit*, Theorem 1, p. 14, and its discussion, p. 15, applied to the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon>0$, $\eta>0$ and $1-\eta\ge\frac23$. Here
--
--   $$
--   K=\frac{(1-\eta)(2-\delta)}{\eta},\qquad\bar\varepsilon=1-\frac2K .
--   $$
--
--   There is no discounting. The commitment type always plays Fight ($c^*=1$), and $p=\mu_0(\omega_R)$ is the prior probability of the rational type. Write $\underline U^M(p)$ and $\overline U^M(p)$ for the lowest and highest Markov equilibrium payoffs of the rational incumbent.
--
--   **Statement.** If $\varepsilon<\bar\varepsilon$, then for every $p\in(0,1)$:
--
--   1. $\overline U^M(1)=\dfrac{2\varepsilon}{1-\varepsilon}$;
--   2. $\underline U^M(p)=K$;
--   3. $\dfrac{2\varepsilon}{1-\varepsilon}<K$.
--
--   Under complete information, Markov play holds the incumbent to the accommodation value $V_0$ (Proposition 2). With reputation, every Markov equilibrium has the rational type fight on path, which yields the Stackelberg payoff $V_*=K$ (Theorem 1). This holds for every prior $p<1$, not only in the limit $p\to1$.
--
--   **Formalization Note.** `upperMarkov` and `lowerMarkov` are the supremum and infimum of the platform model's Markov equilibrium payoff set; the discount-factor argument is $1$, and `fight δ ε η` is the incumbent action $1$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 1, p. 14, and its discussion, p. 15; Proposition 2, p. 12; Section 4, pp. 18-19 (chain-store game, Tables 1-2, ε̄ = 1-2/K)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Theorem 1 (p. 14) and its discussion (p. 15: "relative to Proposition 2 the long-run player attains a strictly higher payoff when they have incentives for reputation formation"), applied to the chain-store game of Section 4 (Tables 1-2, p. 18) without discounting: if ε < ε̄, then for every prior p ∈ (0,1) the worst Markov payoff with reputation (commitment action Fight) is exactly K, while the best complete-information Markov payoff is 2ε/(1-ε) < K. -/
theorem chain_store_markov_reputation_premium (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : ε < epsilonBar δ η) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (game δ ε η).toEnv.upperMarkov (fight δ ε η) 1 1 = 2 * ε / (1 - ε) ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p = K δ η ∧
      2 * ε / (1 - ε) < K δ η := by sorry

end ReputationExit
