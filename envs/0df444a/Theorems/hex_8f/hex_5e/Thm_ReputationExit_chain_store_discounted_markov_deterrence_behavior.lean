-- Prove2me | Theorems.hex_8f.hex_5e.Thm_ReputationExit_chain_store_discounted_markov_deterrence_behavior
-- name    : ReputationExit.chain_store_discounted_markov_deterrence_behavior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:13:45.093248+00:00
-- url     : https://prove2.me/theorems/8f5e1a14-2ced-5c61-93d9-d2a915525f3c
-- title:
--   Discounted chain store, $\varepsilon<\bar\varepsilon$, $d$ near $1$: every Markov equilibrium has the incumbent always fight and entrants never enter
-- statement:
--   The unique Markov behavioral prediction of the chain-store game (the incumbent always fights, entrants never enter) also holds for a discounting incumbent who is patient enough (Luo, *Reputation in the Shadow of Exit*, Section 4, p. 19, third observation after Proposition 4, combined with Theorem 1 at a fixed discount factor, Supplemental Appendix B.3).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon>0$, $\eta>0$ and $1-\eta\ge\frac23$. Here $K=\frac{(1-\eta)(2-\delta)}{\eta}$ and $\bar\varepsilon=1-\frac2K$. The incumbent discounts by $d$. The commitment type always plays Fight, and the rational type has prior probability $p$. Let $\sigma=(\sigma_L,\sigma_S)$ with beliefs $\mu$ be a Markov perfect equilibrium, and let $h$ range over histories of positive probability under $(\sigma_L,\sigma_S)$.
--
--   **Statement.** If $\varepsilon<\bar\varepsilon$, there is $\underline d<1$ such that for every $d\in(\underline d,1)$ and $p\in(0,1)$:
--
--   1. Markov perfect equilibria exist;
--   2. in every Markov perfect equilibrium, at every history $h$ reached with positive probability, $\sigma_L(h)=\delta_{\text{Fight}}$ and the entrant enters with probability $0$;
--   3. the lowest Markov equilibrium payoff of the rational incumbent is
--   $$
--   \underline U^M(d,p)=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)} ,
--   $$
--   the value of fighting forever.
--
--   So deterrence succeeds in every Markov equilibrium, not only for an undiscounted incumbent but for every incumbent patient enough.
--
--   **Formalization Note.** `histProb σ.long σ.short h` is the probability of $h$ under the rational type's strategy. The entrant's mixed action at $h$ is `σ.short h 0`, and the claim is that it gives probability $0$ to `EntrantAction.in_`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 4, p. 19 (third observation after Proposition 4); Theorem 1, p. 14, at a fixed discount factor (Supplemental Appendix B.3, Definition B.1, p. 42); Section 4, p. 18 (Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore MeasureTheory

/-- Luo, arXiv:2404.18884v8, Section 4, p. 19 (third observation after Proposition 4: in Markov strategies "the incumbent always fights and short-run players never enter"), via Theorem 1 at a fixed discount factor (Supplemental Appendix B.3, p. 42): in the chain-store game with ε < ε̄ there is d_low < 1 such that for every discount factor d ∈ (d_low, 1) and prior p ∈ (0,1), Markov equilibria exist; in every one of them, at every history reached with positive probability, the rational incumbent fights and the entrant stays out with probability one; and the lowest Markov payoff equals (1-η)(2-δ)/(1-d(1-η)). -/
theorem chain_store_discounted_markov_deterrence_behavior (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : ε < epsilonBar δ η) :
    ∃ dlow < 1, ∀ d ∈ Set.Ioo dlow 1, ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ((game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p).Nonempty ∧
      (∀ σ μ, (game δ ε η).toEnv.IsMarkovPerfect (fight δ ε η) d p σ μ →
        ∀ h, 0 < (game δ ε η).toEnv.histProb σ.long σ.short h →
          σ.long h = PMF.pure (fight δ ε η) ∧
          ((σ.short h 0 : ProbabilityMeasure EntrantAction) : Measure EntrantAction)
            {EntrantAction.in_} = 0) ∧
      (game δ ε η).toEnv.lowerMarkov (fight δ ε η) d p =
        (1 - η) * (2 - δ) / (1 - d * (1 - η)) := by sorry

end ReputationExit
