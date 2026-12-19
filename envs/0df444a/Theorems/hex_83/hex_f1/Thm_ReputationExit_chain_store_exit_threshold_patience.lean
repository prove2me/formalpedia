-- Prove2me | Theorems.hex_83.hex_f1.Thm_ReputationExit_chain_store_exit_threshold_patience
-- name    : ReputationExit.chain_store_exit_threshold_patience
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:54:18.903343+00:00
-- url     : https://prove2.me/theorems/83f11cb2-53b6-5203-84f6-08f4b1753191
-- title:
--   Chain store: the no-enforcement threshold $\hat\varepsilon(d)$ rises with patience, so failure of enforcement persists at lower $d$
-- statement:
--   In the chain store, the exit rate above which Fight cannot be enforced against staying out rises with patience. As a consequence, if Fight is not enforceable at some discount factor, it is not enforceable at any lower one, and every Markov equilibrium payoff is pinned between the commitment-free payoff and the payoff from the entrants staying out (Luo, *Reputation in the Shadow of Exit*, proof of the converse of Theorem 1, third case, pp. 33-34, discounted form in Appendix B.3, p. 42; chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon\in(0,1)$, $\eta>0$ and $1-\eta\ge\frac23$. For a discount factor $d\in(0,1]$ write
--   $$
--   PF(d)=\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)},\qquad \hat\varepsilon(d)=\frac1d\Big(1-\frac{2-\eta}{PF(d)}\Big).
--   $$
--   Here $PF(d)$ is the discounted payoff of always fighting when entrants always enter, and $\frac{2-\eta}{1-d\varepsilon}$ is the discounted payoff of the stay-out continuation. Let $K=\frac{(1-\eta)(2-\delta)}{\eta}$.
--
--   **Statement.**
--
--   1. The map $d\mapsto\hat\varepsilon(d)$ is strictly increasing on $(0,1]$.
--   2. $\hat\varepsilon(1)=1-\frac{2-\eta}{K}$.
--   3. For every $d\in(0,1]$,
--   $$
--   PF(d)<\frac{2-\eta}{1-d\varepsilon}\iff\hat\varepsilon(d)<\varepsilon .
--   $$
--   4. Let $0<d\le d'\le1$ with $\hat\varepsilon(d')<\varepsilon$. Then for every prior $p\in(0,1)$, every Markov equilibrium payoff $v$ of the long-run player with commitment type Fight at discount factor $d$ satisfies
--   $$
--   v\in\Big[\tfrac{2\varepsilon}{1-d\varepsilon},\ \tfrac{2-\eta}{1-d\varepsilon}\Big]
--   $$
--   (as an unordered interval).
--
--   Item 3 identifies $\hat\varepsilon(d)$ as the exact threshold at which Fight stops being enforceable against staying out at discount factor $d$. Items 1 and 4 say this failure propagates to less patient firms, which complements the fact that the incentive-compatibility threshold $\bar\varepsilon(d)$ also rises with patience.
--
--   **Formalization Note.** `markovPayoffs (fight δ ε η) d p` is the set of Markov equilibrium payoffs at discount factor $d$ and prior $p$, and `Set.uIcc` is the closed interval between two reals in either order. Both thresholds are written inline as functions of $d$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, proof of Theorem 1 (converse), third case, pp. 33-34; Supplemental Appendix B.3, p. 42 (discounted version); Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, proof of Theorem 1 (converse), third case, pp. 33-34, in the discounted form of Appendix B.3 (p. 42), for the chain-store game of Section 4 (Tables 1-2, p. 18): the no-enforcement threshold ε̂(d) = (1 - (2-η)/PF(d))/d is strictly increasing on (0,1] with ε̂(1) = 1 - (2-η)/K; ε > ε̂(d) iff PF(d) < (2-η)/(1-dε); and ε > ε̂(d') confines every Markov payoff at every less patient d ∈ (0,d'] between 2ε/(1-dε) and (2-η)/(1-dε). -/
theorem chain_store_exit_threshold_patience (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) :
    StrictMonoOn (fun d : ℝ => (1 - (2 - η) / ((1 - η) * (2 - δ) / (1 - d * (1 - η)))) / d)
        (Set.Ioc 0 1) ∧
      (1 - (2 - η) / ((1 - η) * (2 - δ) / (1 - 1 * (1 - η)))) / 1 = 1 - (2 - η) / K δ η ∧
      (∀ d : ℝ, d ∈ Set.Ioc (0 : ℝ) 1 →
        ((1 - η) * (2 - δ) / (1 - d * (1 - η)) < (2 - η) / (1 - d * ε) ↔
          (1 - (2 - η) / ((1 - η) * (2 - δ) / (1 - d * (1 - η)))) / d < ε)) ∧
      ∀ d d' : ℝ, 0 < d → d ≤ d' → d' ≤ 1 →
        (1 - (2 - η) / ((1 - η) * (2 - δ) / (1 - d' * (1 - η)))) / d' < ε →
        ∀ p ∈ Set.Ioo (0 : ℝ) 1, (game δ ε η).toEnv.markovPayoffs (fight δ ε η) d p ⊆
          Set.uIcc (2 * ε / (1 - d * ε)) ((2 - η) / (1 - d * ε)) := by sorry

end ReputationExit
