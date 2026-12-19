-- Prove2me | Theorems.hex_bc.hex_6f.Thm_ReputationExit_chain_store_fight_ic_iff
-- name    : ReputationExit.chain_store_fight_ic_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:02:59.693222+00:00
-- url     : https://prove2.me/theorems/bc6fa4fc-9b87-57c0-a26f-57e2c1bcb89d
-- title:
--   Chain-store game: Fight is strictly IC iff $\varepsilon<\bar\varepsilon$, weakly IC iff $\varepsilon\le\bar\varepsilon$
-- statement:
--   An exact characterization of incentive compatibility for Fight in the chain-store game (Luo, *Reputation in the Shadow of Exit*, proof of Proposition 4, pp. 34–35).
--
--   **Setting.** This is the chain-store game of Section 4: Table 1 payoffs with parameter $\delta\in(0,1)$, and Table 2 survival probabilities with $\eta>0$, $1-\eta\ge\frac23$, and $0<\varepsilon<\varepsilon_s$. Write
--
--   $$
--   K=\frac{(1-\eta)(2-\delta)}{\eta},\qquad \varepsilon_s=\frac K{K+2},\qquad \bar\varepsilon=1-\frac2K,\qquad V^0(\varepsilon)=\frac{2\varepsilon}{1-\varepsilon}.
--   $$
--
--   Recall Definition 2 at discount factor $1$. *Strict Fight-incentive compatibility* requires that for every $\beta\in[0,1]$ and every entrant best reply $\alpha$ to the mixture $\beta F+(1-\beta)A$,
--
--   $$
--   f(\alpha,A)\big[v(\alpha,A)+\bar V^0\big]\ <\ f(\alpha,F)\big[v(\alpha,F)+V^*\big],
--   $$
--
--   with $V^*=K$ and $\bar V^0=V^0(\varepsilon)$. *Weak* incentive compatibility replaces $<$ by $\le$.
--
--   **Statement.**
--
--   1. Strict Fight-incentive compatibility holds if and only if $\varepsilon<\bar\varepsilon$.
--   2. Weak Fight-incentive compatibility holds if and only if $\varepsilon\le\bar\varepsilon$.
--
--   The proof of Proposition 4 checks two constraints.
--
--   - The **In** constraint, against an entering entrant, reads $\varepsilon K>\varepsilon(2+V^0(\varepsilon))$, which is equivalent to $\varepsilon<\bar\varepsilon$.
--   - The **Out** constraint, against a staying-out entrant, reads $(1-\eta)\big((2-\delta)+K\big)>(1-\frac\eta2)(2+V^0(\varepsilon))$, which holds for every $\varepsilon\le\bar\varepsilon$.
--
--   This result packages the two constraints into an equivalence, including the knife-edge case $\varepsilon=\bar\varepsilon$, where Fight is weakly but not strictly incentive compatible. Together with Theorem 1 and its converse, this places the boundary between parts (1) and (2) of Proposition 4 exactly at $\bar\varepsilon$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Appendix, proof of Proposition 4, pp. 34-35 (In and Out incentive constraints); Definition 2, pp. 10-11 (incentive compatibility); Section 4, p. 18 (Tables 1-2, Proposition 4)

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
set_option autoImplicit false

namespace ReputationExit

open ChainStore

/-- Luo, arXiv:2404.18884v8, Appendix, proof of Proposition 4, pp. 34-35 (the In constraint "εK > ε(2 + V⁰(ε)) ⟺ ε < ε̄" and the Out constraint, satisfied for all ε ≤ ε̄): for ε ∈ (0, ε_s), strict Fight-incentive compatibility holds iff ε < ε̄, and weak Fight-incentive compatibility holds iff ε ≤ ε̄. -/
theorem chain_store_fight_ic_iff (δ ε η : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) (hη : 0 < η)
    (hη3 : (2 : ℝ) / 3 ≤ 1 - η) (hεs : ε < epsilonS δ η) :
    ((game δ ε η).toEnv.StrictIC 1 (fight δ ε η) ↔ ε < epsilonBar δ η) ∧
    ((game δ ε η).toEnv.WeakIC 1 (fight δ ε η) ↔ ε ≤ epsilonBar δ η) := by sorry

end ReputationExit
