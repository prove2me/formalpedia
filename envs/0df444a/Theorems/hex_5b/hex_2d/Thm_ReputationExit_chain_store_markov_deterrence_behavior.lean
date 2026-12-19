-- Prove2me | Theorems.hex_5b.hex_2d.Thm_ReputationExit_chain_store_markov_deterrence_behavior
-- name    : ReputationExit.chain_store_markov_deterrence_behavior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:08:40.832758+00:00
-- url     : https://prove2.me/theorems/5b2dfae7-081d-53db-ace7-e8a40d891359
-- title:
--   Chain store, $\varepsilon<\bar\varepsilon$: in every Markov equilibrium the incumbent always fights and entrants never enter
-- statement:
--   In the chain-store game with $\varepsilon<\bar\varepsilon$, Markov equilibrium makes a unique behavioral prediction: the incumbent always fights and entrants never enter (Luo, *Reputation in the Shadow of Exit*, Section 4, p. 19, third observation after Proposition 4, a consequence of Theorem 1, p. 14).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon>0$, $\eta>0$ and $1-\eta\ge\frac23$. Here $K=\frac{(1-\eta)(2-\delta)}{\eta}$ and $\bar\varepsilon=1-\frac2K$. There is no discounting. The commitment type always plays Fight, and the rational type has prior probability $p\in(0,1)$. Let $\sigma=(\sigma_L,\sigma_S)$ with beliefs $\mu$ be a Markov perfect equilibrium, and let $h$ range over histories that occur with positive probability when the rational incumbent plays $\sigma_L$ and entrants play $\sigma_S$.
--
--   **Statement.** If $\varepsilon<\bar\varepsilon$ and $p\in(0,1)$, then:
--
--   1. Markov perfect equilibria exist;
--   2. in every Markov perfect equilibrium, at every history $h$ reached with positive probability, the rational incumbent fights for sure, $\sigma_L(h)=\delta_{\text{Fight}}$, and the entrant enters with probability $0$;
--   3. the lowest Markov equilibrium payoff of the rational incumbent is $\underline U^M=K$.
--
--   This is the paper's remark that deterrence is successful in every Markov equilibrium: the incumbent always fights and short-run players never enter. This contrasts with the indeterminacy of behavior in reputation games without the Markov refinement (compare Proposition 3).
--
--   **Formalization Note.** `histProb σ.long σ.short h` is the probability of the history $h$ under the rational type's strategy. The entrant's mixed action at $h$ is `σ.short h 0`, and the claim is that it gives probability $0$ to `EntrantAction.in_`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 4, p. 19 (third observation after Proposition 4); Theorem 1, p. 14; Section 4, p. 18 (Tables 1-2, Proposition 4)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore MeasureTheory

/-- Luo, arXiv:2404.18884v8, Section 4, p. 19 (third observation after Proposition 4: "a unique behavioral prediction in Markov strategies in this game in which the incumbent always fights and short-run players never enter"), via Theorem 1, p. 14: in the undiscounted chain-store game with ε < ε̄ and prior p ∈ (0,1) on the rational type, Markov equilibria exist; in every one of them, at every history reached with positive probability, the rational incumbent fights and the entrant stays out with probability one; and the lowest Markov payoff equals K. -/
theorem chain_store_markov_deterrence_behavior (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : ε < epsilonBar δ η) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) 1 p).Nonempty ∧
      (∀ σ μ, (game δ ε η).toEnv.IsMarkovPerfect (fight δ ε η) 1 p σ μ →
        ∀ h, 0 < (game δ ε η).toEnv.histProb σ.long σ.short h →
          σ.long h = PMF.pure (fight δ ε η) ∧
          ((σ.short h 0 : ProbabilityMeasure EntrantAction) : Measure EntrantAction)
            {EntrantAction.in_} = 0) ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) 1 p = K δ η := by sorry

end ReputationExit
