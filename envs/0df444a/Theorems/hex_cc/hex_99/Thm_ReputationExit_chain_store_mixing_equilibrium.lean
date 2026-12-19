-- Prove2me | Theorems.hex_cc.hex_99.Thm_ReputationExit_chain_store_mixing_equilibrium
-- name    : ReputationExit.chain_store_mixing_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:13:50.375011+00:00
-- url     : https://prove2.me/theorems/cc99d758-2380-5a33-af0b-d8123980b3a1
-- title:
--   Chain store, $\bar\varepsilon<\varepsilon<\min(\varepsilon_s,1-\frac{2-\eta}K)$: a Markov equilibrium pays strictly less than $K$
-- statement:
--   In the undiscounted chain-store game there is a window of exit probabilities in which reputation fails, even though Fight is enforceable against staying out. For every prior close enough to $1$, some Markov equilibrium gives the rational incumbent strictly less than the commitment payoff $K$ (Luo, *Reputation in the Shadow of Exit*, proof of Theorem 1 (converse), pp. 31–34, applied to the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon>0$, $\eta>0$ and $1-\eta\ge\frac23$. Here
--   $$
--   K=\frac{(1-\eta)(2-\delta)}{\eta}
--   $$
--   is the value of fighting forever while entrants stay out. The thresholds are $\bar\varepsilon=1-\frac2K$ (Theorem 1) and $\varepsilon_s$ (Section 4), below which $\frac{2\varepsilon}{1-\varepsilon}<K$. There is no discounting, and the commitment type always fights. Write $\mathcal M(p)$ for the set of rational-type payoffs of Markov perfect equilibria at prior $p$ on the rational type.
--
--   **Statement.** Suppose
--   $$
--   \bar\varepsilon<\varepsilon<\varepsilon_s
--   \qquad\text{and}\qquad
--   \varepsilon<1-\frac{2-\eta}{K}.
--   $$
--   Then there is $p_0<1$ such that for every $p\in(p_0,1)$ some $v\in\mathcal M(p)$ satisfies
--   $$
--   v<K .
--   $$
--
--   The second condition makes Fight strictly enforceable against its own best reply (staying out). The first condition, $\varepsilon>\bar\varepsilon$, makes it not enforceable against a mixture in which entry is a best reply. The equilibrium constructed in the proof has the rational type mixing between Fight and Accommodate. Its value is the entrant's indifference value, which falls strictly below the Stackelberg payoff. This is the mixing branch of the converse of Theorem 1 in a concrete game.
--
--   **Formalization Note.** `markovPayoffs (fight δ ε η) 1 p` is the platform's set of undiscounted Markov-equilibrium payoffs with commitment action Fight at prior $p$ on the rational type.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 1 (converse), p. 15, and its proof, pp. 31-34 (case where c* is enforceable against its own best reply only); Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), pp. 31-34 (the case where c* is enforceable against its own best reply but not against every nearby mixture), applied to the undiscounted chain-store game of Section 4 (Tables 1-2, p. 18): if 1 - 2/K < ε < min(εs, 1 - (2-η)/K), then for every prior p close enough to 1 there is a Markov equilibrium payoff with commitment action Fight strictly below the Stackelberg payoff K. -/
theorem chain_store_mixing_equilibrium (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : epsilonBar δ η < ε) (hεs : ε < epsilonS δ η)
    (hout : ε < 1 - (2 - η) / K δ η) :
    ∃ p0 < 1, ∀ p ∈ Set.Ioo p0 1,
      ∃ v ∈ (game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p, v < K δ η := by sorry

end ReputationExit
