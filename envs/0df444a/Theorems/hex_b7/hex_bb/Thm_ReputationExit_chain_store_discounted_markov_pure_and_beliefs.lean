-- Prove2me | Theorems.hex_b7.hex_bb.Thm_ReputationExit_chain_store_discounted_markov_pure_and_beliefs
-- name    : ReputationExit.chain_store_discounted_markov_pure_and_beliefs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:26:26.748327+00:00
-- url     : https://prove2.me/theorems/b7bb4630-90fd-5858-9ac0-1ca38428483f
-- title:
--   Discounted chain store, $d$ near $1$: Markov equilibria are pure, and accommodation reveals rationality
-- statement:
--   For a patient enough discounting incumbent in the chain-store game with $\varepsilon<\bar\varepsilon$, Markov equilibria are in pure strategies and a single accommodation reveals rationality (Luo, *Reputation in the Shadow of Exit*, Lemma 1, p. 16, and Lemma 3, p. 17, at a fixed discount factor as in Supplemental Appendix B.3, applied to the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon>0$, $\eta>0$ and $1-\eta\ge\frac23$. Here $K=\frac{(1-\eta)(2-\delta)}{\eta}$ and $\bar\varepsilon=1-\frac2K$. The incumbent discounts by $d$. The commitment type always plays Fight, and the rational type has prior probability $p$. Let $(\sigma,\mu)$ be a Markov perfect equilibrium, where $\sigma_L$ is the rational incumbent's strategy and $\mu(h)$ is the belief that the incumbent is rational after history $h$.
--
--   **Statement.** If $\varepsilon<\bar\varepsilon$, there is $\underline d<1$ such that for all $d\in(\underline d,1)$, all $p\in(0,1]$ and every Markov perfect equilibrium $(\sigma,\mu)$ at $(d,p)$:
--
--   1. at every history $h$, $\sigma_L(h)$ is the pure action Fight or the pure action Accommodate;
--   2. at every history $h$ containing an accommodation, $\mu(h)=1$.
--
--   This is the discounted counterpart of the undiscounted statement: asymptotic incentive compatibility of Fight (Definition B.1) lets Lemmas 1 and 3 apply at each fixed discount factor close to $1$.
--
--   **Formalization Note.** `(game δ ε η).toEnv.zero` is the action $0$ (Accommodate), and `fight δ ε η` is the action $1$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Lemma 1, p. 16; Lemma 3, p. 17; Supplemental Appendix B.3 (fixed discount factor, Definition B.1); Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Lemma 1 (p. 16) and Lemma 3 (p. 17) at a fixed discount factor (Supplemental Appendix B.3), applied to the chain-store game of Section 4 (Tables 1-2, p. 18) with ε < ε̄: there is d_low < 1 such that for every discount factor d ∈ (d_low, 1) and prior p ∈ (0,1], in every Markov perfect equilibrium with commitment action Fight the rational incumbent plays a pure action at every history, and after any history in which Accommodate was played the short-run belief puts probability one on the rational type. -/
theorem chain_store_discounted_markov_pure_and_beliefs (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεb : ε < epsilonBar δ η) :
    ∃ dlow < 1, ∀ d ∈ Set.Ioo dlow 1, ∀ p ∈ Set.Ioc (0 : ℝ) 1,
      ∀ (σ : (game δ ε η).toEnv.Strategy) (μ : (game δ ε η).toEnv.History → ℝ),
        (game δ ε η).toEnv.IsMarkovPerfect (fight δ ε η) d p σ μ →
        (∀ h, σ.long h = PMF.pure (fight δ ε η) ∨ σ.long h = PMF.pure (game δ ε η).toEnv.zero) ∧
        (∀ h : (game δ ε η).toEnv.History, (∃ yc ∈ h, yc.2 ≠ fight δ ε η) → μ h = 1) := by sorry

end ReputationExit
