-- Prove2me | Theorems.hex_aa.hex_5a.Thm_ReputationExit_chain_store_folk_theorem
-- name    : ReputationExit.chain_store_folk_theorem
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:39:32.565321+00:00
-- url     : https://prove2.me/theorems/aa5a58da-6d97-5a68-94a1-2b1984377d2c
-- title:
--   Chain-store folk theorem: for $\varepsilon<\bar\varepsilon$, $[\frac{2\varepsilon}{1-\varepsilon},K]\subseteq[\underline U,\overline U]$ under complete information
-- statement:
--   The folk theorem of Proposition 1 holds in the chain-store game whenever $\varepsilon<\bar\varepsilon$ (Luo, *Reputation in the Shadow of Exit*, Proposition 1, p. 12, applied to the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon>0$, $\eta>0$ and $1-\eta\ge\frac23$. Here
--
--   $$
--   K=\frac{(1-\eta)(2-\delta)}{\eta},\qquad \bar\varepsilon=1-\frac2K .
--   $$
--
--   There is no discounting ($\delta=1$ in the paper's notation for the discount factor), and the prior puts probability $1$ on the rational type, $\mu_0(\omega_R)=1$. Fix any commitment action $c^*$. Write $\underline U$ and $\overline U$ for the incumbent's lowest and highest sequential equilibrium payoffs.
--
--   **Statement.** If $\varepsilon<\bar\varepsilon$, sequential equilibria exist and
--
--   $$
--   \Big[\frac{2\varepsilon}{1-\varepsilon},\,K\Big]\subseteq[\underline U,\overline U].
--   $$
--
--   Here $V_0=\frac{2\varepsilon}{1-\varepsilon}$ is the value of accommodating forever and $V^*=K$ is the value of fighting forever, the upper Stackelberg payoff. The condition $\varepsilon<\bar\varepsilon$ is exactly $\bar c$-incentive compatibility of Fight. So every payoff between the static payoff and the Stackelberg payoff is sustainable in a sequential equilibrium without reputation. The constructions use non-Markov punishments. By contrast, under the Markov refinement, complete information pins the incumbent's payoff to $V_0$ (Proposition 2).
--
--   **Formalization Note.** `lowerSeq` and `upperSeq` at prior $1$ are the infimum and supremum of the set of sequential equilibrium payoffs of the platform model, and the discount factor argument is $1$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proposition 1, p. 12; Section 4, p. 18 (chain-store game, Tables 1-2, ε̄ = 1-2/K); IC computation pp. 34-35

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Proposition 1, p. 12 (folk theorem), applied to the chain-store game of Section 4 (Tables 1-2, p. 18): if ε < ε̄ = 1 - 2/K, then with complete information (prior weight 1 on the rational type) sequential equilibria exist and the interval [V_0, V^*] = [2ε/(1-ε), K] of payoffs lies between the lowest and the highest sequential equilibrium payoff of the incumbent, for every commitment action. -/
theorem chain_store_folk_theorem (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : ε < epsilonBar δ η) (cstar : (game δ ε η).toEnv.C) :
    ((game δ ε η).toEnv.seqPayoffs cstar 1 1).Nonempty ∧
      Set.Icc (2 * ε / (1 - ε)) (K δ η) ⊆
        Set.Icc ((game δ ε η).toEnv.lowerSeq cstar 1 1) ((game δ ε η).toEnv.upperSeq cstar 1 1) := by sorry

end ReputationExit
