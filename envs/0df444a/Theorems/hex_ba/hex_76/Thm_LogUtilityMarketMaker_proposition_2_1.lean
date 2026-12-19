-- Prove2me | Theorems.hex_ba.hex_76.Thm_LogUtilityMarketMaker_proposition_2_1
-- name    : LogUtilityMarketMaker.proposition_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:58.333491+00:00
-- url     : https://prove2.me/theorems/ba76f775-1b2e-59a0-b896-5f5cc094047c
-- title:
--   Proposition 2.1 — the number of solutions of $F$ is $\lfloor 1/p_\omega\rfloor$
-- statement:
--   In the Boolean betting market with $n$ events, let $k<2^n$ two-clause securities $F_1,\dots,F_k$ each be bought in quantity $q=C_0(2^n-1)$, $C_0>0$. For every solution $\omega$ of $F=F_1\wedge\dots\wedge F_k$, the number of solutions of $F$ equals $\lfloor 1/p_\omega\rfloor$, where $p_\omega=\frac{1/(C'-q_\omega)}{\sum_\sigma 1/(C'-q_\sigma)}$ is the CLUM price of the indicator security of $\omega$ at the resulting state.
--
--   Differences from the source:
--   - reading: the proposition's q and ω are fixed by context → q = C₀(2ⁿ − 1) and ω any satisfying assignment of F are hypotheses; reason: PDF p. 4 sets q = C₀(2ⁿ − 1), and Algorithm 1 prices ω only when ω satisfies F
--   - reading: p_j = −∂C/∂q_j = (1/(C − q_j))/Σ_i 1/(C − q_i) → p_ω is the positive ratio; reason: the printed minus sign contradicts the printed ratio, which is the price used in the proof
--   - encoding: outcomes Ω with N = 2ⁿ, the four printed security forms, ⌊·⌋ → assignments Fin n → Bool, clauses of two (event, truth value) literals on distinct events, Int.floor with the count cast to ℤ; reason: same objects
-- source:
--   Papireddygari, Wang, Waggoner and Pennock, Efficiency of Constant Log Utility Market Makers, arXiv:2510.12952v1, Proposition 2.1, PDF p. 3

import Mathlib
import Definitions.hex_42.hex_6b.Def_LogUtilityMarketMaker_BooleanMarket

namespace LogUtilityMarketMaker

/-- arXiv:2510.12952v1, Proposition 2.1 (PDF p. 3, with the choice `q = C₀(2ⁿ − 1)` of PDF p. 4):
`k < 2ⁿ` two-clause securities `F₁, …, F_k` on `n` events are each bought in quantity
`C₀(2ⁿ − 1)`; for every solution `ω` of `F = F₁ ∧ ⋯ ∧ F_k`, the number of solutions of `F` equals
`⌊1/p_ω⌋`, where `p_ω` is the CLUM price of the indicator security of `ω`. -/
theorem proposition_2_1 (n k : ℕ) (hk : k < 2 ^ n) (F : Fin k → TwoClause n)
    (C0 : ℝ) (hC0 : 0 < C0) (ω : Fin n → Bool) (hω : ∀ i, (F i).Sat ω) :
    ((solutions F).card : ℤ) =
      ⌊1 / outcomePrice C0 (boolState F (C0 * (2 ^ n - 1))) ω⌋ := by sorry

end LogUtilityMarketMaker
