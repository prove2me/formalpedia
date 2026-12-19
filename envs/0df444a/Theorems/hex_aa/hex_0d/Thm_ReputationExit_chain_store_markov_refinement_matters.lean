-- Prove2me | Theorems.hex_aa.hex_0d.Thm_ReputationExit_chain_store_markov_refinement_matters
-- name    : ReputationExit.chain_store_markov_refinement_matters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:49:36.787396+00:00
-- url     : https://prove2.me/theorems/aa0da0f2-64dd-5bd9-ad5b-51cb414a0051
-- title:
--   Chain-store game: for $\varepsilon<\bar\varepsilon$ the lowest sequential payoff stays below the Markov payoff $K$
-- statement:
--   In the chain-store game, the lowest sequential-equilibrium payoff stays strictly below the Markov (Stackelberg) payoff $K$, so the Markov refinement is essential (Luo, *Reputation in the Shadow of Exit*, Section 4, pp. 18–19).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon>0$, $\eta>0$, $1-\eta\ge\frac23$. Let
--
--   $$
--   K=\frac{(1-\eta)(2-\delta)}{\eta},\qquad \bar\varepsilon=1-\frac2K ,
--   $$
--
--   and assume $0<\varepsilon<\bar\varepsilon$. The game has no time discounting. The commitment type plays Fight, and $p=\mu_0(\omega_R)$ is the prior probability of the rational type.
--
--   **Statement.**
--
--   1. $\varepsilon(2+K)<K$.
--   2. For all $p<1$ sufficiently close to $1$:
--      - there are both sequential equilibria and Markov perfect equilibria;
--      - the lowest Markov payoff equals $K$;
--      - the lowest sequential-equilibrium payoff $\underline U(p)$ satisfies
--   $$
--   \underline U(p)\ <\ K-\frac{K-\varepsilon(2+K)}{2}.
--   $$
--
--   So as $p\to1$, the long-run player's worst sequential-equilibrium payoff stays a fixed distance below the Stackelberg payoff $V^*=K$. This holds even though the unique Markov prediction attains $K$ exactly and the player does not discount the future at all. This is the second observation after Proposition 4. In contrast to Fudenberg–Levine (1989), reputation alone does not secure the Stackelberg payoff when actions affect exit, and the Markov refinement is what restores the payoff selection.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 4, p. 18 (Proposition 4, parts (1) and (3)) and p. 19 (second observation after Proposition 4)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open Filter Topology ChainStore

/-- Luo, arXiv:2404.18884v8, Section 4, pp. 18-19 (Proposition 4 (1) and (3), and the second observation after it: "reputation can fail with exit even with extremely patient players ... the Markovian refinement is critical"): for ε ∈ (0, ε̄), ε(2+K) < K, and for all priors p = μ₀(ω_R) close enough to 1 the lowest sequential-equilibrium payoff lies below the unique Markov payoff K by at least (K - ε(2+K))/2. -/
theorem chain_store_markov_refinement_matters (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : ε < epsilonBar δ η) :
    ε * (2 + K δ η) < K δ η ∧
    ∀ᶠ p in 𝓝[<] (1 : ℝ),
      ((game δ ε η).toEnv.seqPayoffs (fight δ ε η) 1 p).Nonempty ∧
      ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p).Nonempty ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p = K δ η ∧
      (game δ ε η).toEnv.lowerSeq (fight δ ε η) 1 p <
        (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p - (K δ η - ε * (2 + K δ η)) / 2 := by sorry

end ReputationExit
