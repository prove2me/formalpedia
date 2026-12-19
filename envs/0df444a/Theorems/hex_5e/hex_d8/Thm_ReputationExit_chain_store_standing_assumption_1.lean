-- Prove2me | Theorems.hex_5e.hex_d8.Thm_ReputationExit_chain_store_standing_assumption_1
-- name    : ReputationExit.chain_store_standing_assumption_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:17:54.061617+00:00
-- url     : https://prove2.me/theorems/5ed8eaa7-0c33-5a94-a335-5461413eee88
-- title:
--   Chain-store game: the standing assumptions and Assumption 1 hold for $\delta,\varepsilon,\eta\in(0,1)$
-- statement:
--   The chain-store game satisfies the paper's standing assumptions and Assumption 1 (Luo, *Reputation in the Shadow of Exit*, proof of Proposition 4, p. 34; Section 2.1, pp. 7–8).
--
--   **Setting.** This is the chain-store game of Section 4. The entrant chooses In or Out. The incumbent chooses Accommodate ($c=0$) or Fight ($c=1$), so $C=\{0,1\}$. Payoffs are given by Table 1 (incumbent: $0,2$ after In and $2-\delta,2$ after Out, for Fight and Accommodate respectively). Survival probabilities are given by Table 2: $\varepsilon$ after In, $1-\eta$ after (Out, Fight), and $1-\eta/2$ after (Out, Accommodate). The public signal is trivial. Assume $\delta,\varepsilon,\eta\in(0,1)$.
--
--   **Statement.**
--
--   1. **Standing assumptions** (pp. 7–8). These are:
--      - $C$ is countable;
--      - the entrant's payoff $u$ and the incumbent's payoff $v$ are bounded and continuous, with $v\ge0$;
--      - the signal distribution is a probability vector, measurable in the entrant's action;
--      - for some $\xi>0$, the survival probability $f$ is continuous with $0<f\le1-\xi$.
--   2. **Assumption 1.** For every entrant action $a$ and every $m\ge0$,
--   $$
--   \{0\}=\arg\max_{c\in C} f(a,c)\,[v(a,c)+m]=\arg\max_{c\in C}v(a,c),
--   $$
--   so Accommodate is the incumbent's dominant stage action, even when a continuation value $m$ is at stake.
--
--   These are the hypotheses under which the general results of Section 3 (Theorem 1) and of the supplemental appendix (Theorem 3) apply to the chain store. The proof of Proposition 4 asserts Assumption 1 without detail. The key comparisons are $2>2-\delta$ (because $\delta>0$) and $1-\eta/2>1-\eta$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, proof of Proposition 4, p. 34 ("one can verify that Assumption 1 holds"); Section 2.1, pp. 7-8 (standing assumptions and Assumption 1); Section 4, p. 18 (Tables 1-2)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Appendix, proof of Proposition 4, p. 34 ("Since δ ∈ (0,1), one can verify that Assumption 1 holds"), with the standing assumptions of Section 2.1, pp. 7-8: for δ, ε, η ∈ (0,1), the chain-store stage game (Tables 1-2, p. 18) satisfies the standing assumptions (countable C; bounded continuous u, v; v ≥ 0; probability signals; continuous survival in (0, 1-ξ]) and Assumption 1. -/
theorem chain_store_standing_assumption_1 (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    (game δ ε η).Standing ∧ (game δ ε η).Assumption1 := by sorry

end ReputationExit
