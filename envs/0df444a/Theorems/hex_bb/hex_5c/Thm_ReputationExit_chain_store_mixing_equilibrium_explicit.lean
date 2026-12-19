-- Prove2me | Theorems.hex_bb.hex_5c.Thm_ReputationExit_chain_store_mixing_equilibrium_explicit
-- name    : ReputationExit.chain_store_mixing_equilibrium_explicit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:12:51.143887+00:00
-- url     : https://prove2.me/theorems/bb5c7667-fa84-5ec3-8a3c-a81c89e114de
-- title:
--   Chain store: closed-form mixing Markov equilibrium payoff $K-x^*K(1-\varepsilon)$ when Fight fails IC against entry
-- statement:
--   In the chain store, when Fight is enforceable against staying out but not against entry, the mixing Markov equilibrium of the converse of Theorem 1 can be computed in closed form (Luo, *Reputation in the Shadow of Exit*, proof of the converse of Theorem 1, second case, pp. 32-33; entrant best reply from the proof of Proposition 4, p. 34; chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the undiscounted chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon>0$, $\eta>0$ and $1-\eta\ge\frac23$. Proposition 4 defines
--   $$
--   K=\frac{(1-\eta)(2-\delta)}{\eta},\qquad \varepsilon_s=\frac K{K+2},\qquad \bar\varepsilon=1-\frac2K .
--   $$
--   Here $K$ is the commitment payoff of Fight and $\frac{2\varepsilon}{1-\varepsilon}$ is the static Nash payoff.
--
--   **Statement.** Suppose
--   $$
--   \bar\varepsilon<\varepsilon<\varepsilon_s\qquad\text{and}\qquad \varepsilon<1-\frac{2-\eta}{K}.
--   $$
--   Let
--   $$
--   a=\varepsilon\Big(\frac{2}{1-\varepsilon}-K\Big),\qquad b=K-\frac{2-\eta}{1-\varepsilon},\qquad x^*=\frac{b}{a+b}.
--   $$
--   Then:
--
--   1. $a>0$ and $b>0$, so $x^*\in(0,1)$;
--   2. the value $v^*=K-x^*K(1-\varepsilon)$ satisfies
--   $$
--   \frac{2\varepsilon}{1-\varepsilon}<v^*<K ;
--   $$
--   3. for every prior $p\in(\frac12,1)$ on the rational type, $v^*$ is a Markov equilibrium payoff of the long-run player with commitment type Fight.
--
--   In the construction of the paper, the entrant enters with probability $x^*$ at the initial history, which is exactly the probability making the rational incumbent indifferent between Fight and Accommodate. Indifference of the entrant requires the posterior probability of Fight to equal $\frac12$, which is feasible precisely when $p>\frac12$. Thus the loss relative to the commitment payoff is $K-v^*=x^*K(1-\varepsilon)>0$.
--
--   **Formalization Note.** `markovPayoffs (fight δ ε η) 1 p` is the set of Markov equilibrium payoffs at discount factor $1$ and prior $p$ on the rational type. The value $x^*$ is introduced with a local `let`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, proof of Theorem 1 (converse), second case, pp. 32-33; proof of Proposition 4, p. 34 (entrant best reply N(beta F)); Section 4, p. 18 (Tables 1-2, K, epsilon_s, epsilon-bar)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), second case, pp. 32-33, with the entrant's best reply N(βF) from the proof of Proposition 4 (p. 34), in the chain-store game of Section 4 (Tables 1-2, p. 18): for ε̄ < ε < ε_s and ε < 1 - (2-η)/K, the indifference condition pins down the entry probability x* = b/(a+b) with a = ε(2/(1-ε) - K) > 0 and b = K - (2-η)/(1-ε) > 0, and for every prior p ∈ (1/2,1) the value K - x* K (1-ε), which lies strictly between 2ε/(1-ε) and K, is a Markov equilibrium payoff. -/
theorem chain_store_mixing_equilibrium_explicit (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : epsilonBar δ η < ε) (hεs : ε < epsilonS δ η)
    (hout : ε < 1 - (2 - η) / K δ η) :
    0 < ε * (2 / (1 - ε) - K δ η) ∧ 0 < K δ η - (2 - η) / (1 - ε) ∧
    (let x := (K δ η - (2 - η) / (1 - ε)) /
        (ε * (2 / (1 - ε) - K δ η) + (K δ η - (2 - η) / (1 - ε)))
     0 < x ∧ x < 1 ∧
     2 * ε / (1 - ε) < K δ η - x * K δ η * (1 - ε) ∧ K δ η - x * K δ η * (1 - ε) < K δ η ∧
     ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1,
       K δ η - x * K δ η * (1 - ε) ∈ (game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p) := by sorry

end ReputationExit
