-- Prove2me | Theorems.hex_6b.hex_02.Thm_ReputationExit_chain_store_markov_pure_and_beliefs
-- name    : ReputationExit.chain_store_markov_pure_and_beliefs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:20:02.481579+00:00
-- url     : https://prove2.me/theorems/6b02de8d-9a8f-5eb0-8340-647e3374c318
-- title:
--   Chain store, $\varepsilon<\bar\varepsilon$: Markov equilibria are pure (Lemma 3), and accommodation reveals rationality (Lemma 1)
-- statement:
--   In the chain-store game with $\varepsilon<\bar\varepsilon$, Markov equilibria never involve mixing by the incumbent, and a single accommodation fully reveals rationality (Luo, *Reputation in the Shadow of Exit*, Lemma 1, p. 16, and Lemma 3, p. 17, applied to the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon>0$, $\eta>0$ and $1-\eta\ge\frac23$. Here $K=\frac{(1-\eta)(2-\delta)}{\eta}$ and $\bar\varepsilon=1-\frac2K$. There is no discounting. The commitment type always plays Fight, and the rational type has prior probability $p\in(0,1]$. Let $(\sigma,\mu)$ be a Markov perfect equilibrium, where $\sigma_L$ is the rational incumbent's strategy and $\mu(h)$ is the short-run belief that the incumbent is rational after history $h$.
--
--   **Statement.** If $\varepsilon<\bar\varepsilon$, then:
--
--   1. at every history $h$ (on or off the path), $\sigma_L(h)$ is either the pure action Fight or the pure action Accommodate;
--   2. at every history $h$ in which the incumbent played Accommodate at least once, $\mu(h)=1$.
--
--   Part 2 is Lemma 1 of the paper: any deviation from the commitment action reveals the rational type. Part 1 is Lemma 3: the incumbent never mixes in a Markov equilibrium. Together with Lemma 2 (here automatic, since the incumbent has only the two actions $\{0,c^*\}$), these are the ingredients of the proof of Theorem 1 in the chain-store case.
--
--   **Formalization Note.** `(game δ ε η).toEnv.zero` is the action $0$ (Accommodate), and `fight δ ε η` is the action $1$. A history is a list of (signal, incumbent action) pairs, and part 2 assumes that some entry of $h$ has incumbent action different from Fight.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Lemma 1, p. 16; Lemma 3, p. 17; Section 4, p. 18 (chain-store game, Tables 1-2, ε̄ = 1-2/K)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Lemma 1 (p. 16) and Lemma 3 (p. 17), applied to the chain-store game of Section 4 (Tables 1-2, p. 18) with ε < ε̄ and no discounting: in every Markov perfect equilibrium with commitment action Fight and prior p ∈ (0,1], the rational incumbent plays a pure action (Fight or Accommodate) at every history, and after any history in which Accommodate was played the short-run belief puts probability one on the rational type. -/
theorem chain_store_markov_pure_and_beliefs (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : ε < epsilonBar δ η) (p : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (σ : (game δ ε η).toEnv.Strategy) (μ : (game δ ε η).toEnv.History → ℝ)
    (hσ : (game δ ε η).toEnv.IsMarkovPerfect (fight δ ε η) 1 p σ μ) :
    (∀ h, σ.long h = PMF.pure (fight δ ε η) ∨ σ.long h = PMF.pure (game δ ε η).toEnv.zero) ∧
      (∀ h : (game δ ε η).toEnv.History, (∃ yc ∈ h, yc.2 ≠ fight δ ε η) → μ h = 1) := by sorry

end ReputationExit
