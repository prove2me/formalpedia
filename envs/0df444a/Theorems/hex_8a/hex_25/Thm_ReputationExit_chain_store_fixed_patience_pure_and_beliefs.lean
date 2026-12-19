-- Prove2me | Theorems.hex_8a.hex_25.Thm_ReputationExit_chain_store_fixed_patience_pure_and_beliefs
-- name    : ReputationExit.chain_store_fixed_patience_pure_and_beliefs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:23:42.593759+00:00
-- url     : https://prove2.me/theorems/8a25a254-b370-537f-854b-8b86f91de69a
-- title:
--   Chain store at a fixed discount factor, Fight incentive compatible: Markov strategies are pure and accommodation reveals rationality
-- statement:
--   This is the structure of Markov equilibria in the chain store at any fixed discount factor at which Fight is strictly incentive compatible. The rational incumbent never mixes, and a single accommodation reveals it (Luo, *Reputation in the Shadow of Exit*, Lemma 1, p. 16, and Lemma 3, p. 17, at a fixed discount factor as in Appendix B.3, p. 42, in the chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon\in(0,1)$, $\eta>0$ and $1-\eta\ge\frac23$. The incumbent discounts at $d\in(0,1]$, and the commitment type always fights. Write
--   $$
--   V_0(d)=\frac{2\varepsilon}{1-d\varepsilon},\qquad PF(d)=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)} .
--   $$
--   Let $(\sigma,\mu)$ be a Markov perfect equilibrium at prior $p\in(0,1]$ on the rational type, where $\mu(h)$ is the posterior probability of the rational type after history $h$.
--
--   **Statement.** Suppose
--   $$
--   V_0(d)<d\varepsilon\,PF(d)\qquad\text{and}\qquad (2-\eta)+d\Big(1-\frac\eta2\Big)V_0(d)<PF(d),
--   $$
--   which is strict incentive compatibility of Fight at $d$. Then:
--
--   1. at every history $h$, $\sigma_L(h)$ is either pure Fight or pure Accommodate (Lemma 3);
--   2. at every history $h$ in which the incumbent has accommodated at least once, $\mu(h)=1$ (Lemma 1).
--
--   These two facts reduce the analysis of Markov equilibria to pure strategies with a single reputational state that collapses at the first accommodation. Theorem 1's payoff characterization rests on them.
--
--   **Formalization Note.** Histories are lists of pairs (public signal, incumbent action). The hypothesis `∃ yc ∈ h, yc.2 ≠ fight δ ε η` says that some action other than Fight appears in $h$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Lemma 1, p. 16; Lemma 3, p. 17; Appendix B.3, p. 42; Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Lemma 1 (p. 16) and Lemma 3 (p. 17) at a fixed discount factor (Appendix B.3, p. 42), in the chain-store game of Section 4 (Tables 1-2, p. 18): at d ∈ (0,1] where Fight is strictly incentive compatible, every Markov perfect equilibrium at a prior p ∈ (0,1] has the rational incumbent playing a pure action (Fight or Accommodate) at every history, and puts belief one on the rational type after any history containing an Accommodate. -/
theorem chain_store_fixed_patience_pure_and_beliefs (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (d : ℝ) (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hin : 2 * ε / (1 - d * ε) < d * ε * ((1 - η) * (2 - δ) / (1 - d * (1 - η))))
    (hout : (2 - η) + d * (1 - η / 2) * (2 * ε / (1 - d * ε)) <
      (1 - η) * (2 - δ) / (1 - d * (1 - η)))
    (p : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (σ : (game δ ε η).toEnv.Strategy) (μ : (game δ ε η).toEnv.History → ℝ)
    (hσ : (game δ ε η).toEnv.IsMarkovPerfect (fight δ ε η) d p σ μ) :
    (∀ h, σ.long h = PMF.pure (fight δ ε η) ∨ σ.long h = PMF.pure (game δ ε η).toEnv.zero) ∧
    (∀ h : (game δ ε η).toEnv.History, (∃ yc ∈ h, yc.2 ≠ fight δ ε η) → μ h = 1) := by sorry

end ReputationExit
