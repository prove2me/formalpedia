-- Prove2me | Theorems.hex_ba.hex_e5.Thm_ReputationExit_chain_store_discounted_no_pooling
-- name    : ReputationExit.chain_store_discounted_no_pooling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:01:42.970582+00:00
-- url     : https://prove2.me/theorems/bae5e663-0242-5ea8-ae29-3b48655263d1
-- title:
--   Discounted chain store, $1-\frac{2-\eta}K<\varepsilon<\varepsilon_s$: no Markov equilibrium has the incumbent fight for sure at the start
-- statement:
--   When the chain store's exit after entry is mild enough, Markov equilibrium never has the rational incumbent pool with the fighting type, even for a patient incumbent (Luo, *Reputation in the Shadow of Exit*, Supplemental Appendix B.3, Theorem 3 (converse), p. 42, via the third case of the proof of Theorem 1 (converse), pp. 33–34; chain-store game of Section 4, p. 18).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\varepsilon>0$, $\eta>0$ and $1-\eta\ge\frac23$. Here
--
--   $$
--   K=\frac{(1-\eta)(2-\delta)}{\eta},\qquad \varepsilon_s=\frac{K}{K+2}.
--   $$
--
--   The incumbent discounts by $d$, and the commitment type always fights. Let $(\sigma,\mu)$ be a Markov perfect equilibrium for prior $p\in(0,1)$ on the rational type.
--
--   **Statement.** Suppose
--
--   $$
--   1-\frac{2-\eta}{K}<\varepsilon<\varepsilon_s .
--   $$
--
--   Then for discount factors $d<1$ arbitrarily close to $1$ (frequently as $d\to1^-$), for every $p\in(0,1)$ and every Markov perfect equilibrium $(\sigma,\mu)$, the rational incumbent accommodates with positive probability at the initial history:
--
--   $$
--   \sigma_L(\varnothing)(\text{Accommodate})>0 .
--   $$
--
--   In this range, fighting forever is not enforceable even when entrants stay out. The value of Fight against staying out, $\frac{(1-\eta)(2-\delta)}{1-d(1-\eta)}$, falls below the one-shot deviation value $(2-\eta)+d(1-\frac\eta2)\frac{2\varepsilon}{1-d\varepsilon}$. So the rational type cannot pool on Fight, in contrast with the case $\varepsilon<\bar\varepsilon$, where every Markov equilibrium has the incumbent always fight. The interval is nonempty for all admissible parameters, because $\eta(K+2)<4$.
--
--   **Formalization Note.** `σ.long [] (game δ ε η).toEnv.zero` is the probability that the rational type's first-period mixed action assigns to the action $0$ (Accommodate). The conclusion holds frequently in `𝓝[<] 1`.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Supplemental Appendix B.3, Theorem 3 (converse), p. 42, with the third case of the proof of Theorem 1 (converse), pp. 33-34; Section 4, p. 18 (chain-store game, Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore Filter Topology

/-- Luo, arXiv:2404.18884v8, Theorem 3 (converse), p. 42, third case of the proof of Theorem 1 (converse), pp. 33-34 (c* not even enforceable against its own best reply), applied to the chain-store game of Section 4 (Tables 1-2, p. 18): if 1 - (2-η)/K < ε < ε_s, then for discount factors d arbitrarily close to 1, in every Markov equilibrium with commitment action Fight and any prior p ∈ (0,1), the rational incumbent accommodates with positive probability in the first period. -/
theorem chain_store_discounted_no_pooling (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεs : ε < epsilonS δ η)
    (hfail : 1 - (2 - η) / K δ η < ε) :
    ∃ᶠ d in 𝓝[<] (1 : ℝ), ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∀ (σ : (game δ ε η).toEnv.Strategy)
      (μ : (game δ ε η).toEnv.History → ℝ),
      (game δ ε η).toEnv.IsMarkovPerfect (fight δ ε η) d p σ μ →
        σ.long [] (game δ ε η).toEnv.zero ≠ 0 := by sorry

end ReputationExit
