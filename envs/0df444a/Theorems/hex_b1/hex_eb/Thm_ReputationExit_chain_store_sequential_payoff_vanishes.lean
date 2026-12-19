-- Prove2me | Theorems.hex_b1.hex_eb.Thm_ReputationExit_chain_store_sequential_payoff_vanishes
-- name    : ReputationExit.chain_store_sequential_payoff_vanishes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:05:48.888998+00:00
-- url     : https://prove2.me/theorems/b1eb352c-d684-503c-adb6-475f60cad701
-- title:
--   Chain-store game: sequential payoffs can be arbitrarily low while every Markov equilibrium pays $K$
-- statement:
--   With exit, sequential equilibrium cannot protect the chain-store incumbent, while Markov equilibrium secures the Stackelberg payoff (Luo, *Reputation in the Shadow of Exit*, Introduction, p. 4; Proposition 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\eta>0$, $1-\eta\ge\frac23$, and survival probability $\varepsilon$ after entry. Let
--
--   $$
--   K=\frac{(1-\eta)(2-\delta)}{\eta},\qquad\bar\varepsilon=1-\frac2K .
--   $$
--
--   There is no time discounting. The commitment type plays Fight, and $p=\mu_0(\omega_R)$ is the prior probability of the rational type.
--
--   **Statement.**
--
--   1. $K>2$, and hence $\bar\varepsilon>0$.
--   2. For every $\zeta>0$ there is $\varepsilon_0>0$ with the following property. For every $\varepsilon\in(0,\varepsilon_0)$ and every prior $p<1$ sufficiently close to $1$:
--      - the sets of sequential-equilibrium and Markov-equilibrium payoffs are nonempty;
--      - the lowest sequential-equilibrium payoff satisfies $\underline U(p)<\zeta$;
--      - the lowest Markov payoff equals $K$.
--
--   This is the contrast drawn in the introduction. When accommodating an entrant can end the game, the unique Markov equilibrium secures the incumbent's Stackelberg payoff $K$. Sequential equilibrium, by contrast, can push the incumbent's payoff arbitrarily close to $0$ once survival after entry is unlikely, no matter how likely the rational type is. This differs sharply from the chain-store game without exit.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Introduction, p. 4 (chain store: Markov vs sequential equilibrium); Section 4, p. 18 (Proposition 4, parts (1) and (3)); Appendix, proof of Proposition 4, pp. 34-35 (K > 2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open Filter Topology ChainStore

/-- Luo, arXiv:2404.18884v8, Introduction, p. 4 ("in sequential equilibrium, the long-run player's payoff may secure only their minimax payoff ... in Markov equilibrium ... secures the long-run player their Stackelberg payoff") and Proposition 4 (1), (3), p. 18: in the chain-store game K > 2 and ε̄ > 0, and for every ζ > 0 there is ε₀ > 0 such that for all ε ∈ (0, ε₀) and all priors p close to 1 the lowest sequential-equilibrium payoff is below ζ while the lowest Markov payoff equals K. -/
theorem chain_store_sequential_payoff_vanishes (δ η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : (2 : ℝ) / 3 ≤ 1 - η) :
    2 < K δ η ∧ 0 < epsilonBar δ η ∧
    ∀ ζ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ᶠ p in 𝓝[<] (1 : ℝ),
      ((game δ ε η).toEnv.seqPayoffs (fight δ ε η) 1 p).Nonempty ∧
      (game δ ε η).toEnv.lowerSeq (fight δ ε η) 1 p < ζ ∧
      ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p).Nonempty ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p = K δ η := by sorry

end ReputationExit
