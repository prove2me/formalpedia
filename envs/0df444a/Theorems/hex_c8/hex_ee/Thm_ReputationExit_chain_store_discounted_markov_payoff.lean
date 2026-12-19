-- Prove2me | Theorems.hex_c8.hex_ee.Thm_ReputationExit_chain_store_discounted_markov_payoff
-- name    : ReputationExit.chain_store_discounted_markov_payoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:21:05.785708+00:00
-- url     : https://prove2.me/theorems/c8eefcec-1806-5aec-b4d0-5d8fc2f3dc01
-- title:
--   Discounted chain-store game: for $\varepsilon<\bar\varepsilon$ the lowest Markov payoff tends to $K$ as $d\to1$
-- statement:
--   Proposition 4(1) survives discounting: in the patient limit of the discounted chain-store game, every Markov equilibrium pays the incumbent the Stackelberg payoff $K$ (Luo, *Reputation in the Shadow of Exit*, Supplemental Appendix B.3, Theorem 3, p. 42; Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, Table 2 survival probabilities with $\eta>0$, $1-\eta\ge\frac23$, and $0<\varepsilon<\varepsilon_s$. Here
--
--   $$
--   K=\frac{(1-\eta)(2-\delta)}\eta,\qquad\varepsilon_s=\frac K{K+2},\qquad\bar\varepsilon=1-\frac2K .
--   $$
--
--   The incumbent discounts the future at rate $d\in(0,1)$. The commitment type plays Fight, and the rational type has prior probability $p\in(0,1)$. Write $\underline U^M(d)$ for the incumbent's lowest Markov perfect equilibrium payoff at discount factor $d$.
--
--   **Statement.** Suppose in addition that $\varepsilon<\bar\varepsilon$. Then:
--
--   1. for all $d<1$ sufficiently close to $1$, the discounted game has a Markov perfect equilibrium;
--   2. as $d\to1^-$,
--   $$
--   \underline U^M(d)\ \longrightarrow\ K .
--   $$
--
--   This is the discounted counterpart of Proposition 4(1), which states $\underline U^M=V^*=K$ in the undiscounted game. It instantiates Theorem 3. Fight asymptotically satisfies strict incentive compatibility when $\varepsilon<\bar\varepsilon$, it is the lower Stackelberg action for $d$ near $1$, and the chain store satisfies the standing assumptions and Assumption 1. Hence $|\underline U^M(d)-V_*(d)|\to0$. Moreover, the discounted Stackelberg payoff satisfies $V_*(d)\to K$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Supplemental Appendix B.3, Definition B.1 and Theorem 3, p. 42; Section 4, p. 18 (Proposition 4 (1)); Appendix, proof of Proposition 4, pp. 34-35

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted
set_option autoImplicit false

namespace ReputationExit

open Filter Topology ChainStore

/-- Luo, arXiv:2404.18884v8, Supplemental Appendix B.3, Theorem 3, p. 42, applied to the chain-store game (Section 4, Proposition 4 (1), p. 18): for ε ∈ (0, ε̄) and any prior p ∈ (0,1) on the rational type, the discounted game with commitment type Fight has Markov equilibria for all discount factors d close to 1, and the lowest Markov payoff converges to K = (1-η)(2-δ)/η as d → 1. -/
theorem chain_store_discounted_markov_payoff (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hη : 0 < η) (hη3 : 2 / 3 ≤ 1 - η)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (epsilonS δ η)) (hbar : ε < epsilonBar δ η)
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ᶠ d in 𝓝[<] (1 : ℝ), ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p).Nonempty) ∧
    Tendsto (fun d => (game δ ε η).toEnv.lowerMarkov (fight δ ε η) d p) (𝓝[<] (1 : ℝ))
      (𝓝 (K δ η)) := by sorry

end ReputationExit
