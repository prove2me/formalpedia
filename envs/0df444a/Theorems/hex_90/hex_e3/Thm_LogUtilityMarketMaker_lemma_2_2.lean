-- Prove2me | Theorems.hex_90.hex_e3.Thm_LogUtilityMarketMaker_lemma_2_2
-- name    : LogUtilityMarketMaker.lemma_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:31:15.359714+00:00
-- url     : https://prove2.me/theorems/90e32468-9b3c-55b0-856f-44cbb7fe2f16
-- title:
--   Lemma 2.2 (corrected: $k\ge1$, $q>0$) — $C'(q)-k\cdot q<C_0$
-- statement:
--   In the Boolean betting market with $n$ events, let $1\le k<2^n$ two-clause securities $F_1,\dots,F_k$ (each on two distinct events) each be bought in the same quantity $q>0$, and let $C'$ be the CLUM cost (initial cost $C_0>0$) of the resulting state $q_\omega=q\cdot|\{i:\omega\models F_i\}|$. Then $C'-k\cdot q<C_0$.
--
--   Differences from the source:
--   - correction: no condition on k or on the quantity q → 1 ≤ k and q > 0; reason: for k = 0 or q = 0 the state is 0, C′ = C₀ and C′ − k·q = C₀ is not < C₀; the source has F = F₁ ∧ ⋯ ∧ F_k with at least one clause and q = C₀(2ⁿ − 1) > 0 (PDF p. 4)
--   - generalization: the quantity q = C₀(2ⁿ − 1) chosen on PDF p. 4 → every quantity q > 0; reason: the proof uses only q > 0; q = C₀(2ⁿ − 1) is a special case
--   - encoding: outcomes Ω with N = 2ⁿ and securities A_{i₁} ∨ A_{i₂}, Ā_{i₁} ∨ A_{i₂}, A_{i₁} ∨ Ā_{i₂}, Ā_{i₁} ∨ Ā_{i₂} → assignments Fin n → Bool and clauses given by two (event, truth value) literals on distinct events; reason: the four printed forms are exactly the four sign choices
-- source:
--   Papireddygari, Wang, Waggoner and Pennock, Efficiency of Constant Log Utility Market Makers, arXiv:2510.12952v1, Lemma 2.2, PDF p. 4

import Mathlib
import Definitions.hex_42.hex_6b.Def_LogUtilityMarketMaker_BooleanMarket

namespace LogUtilityMarketMaker

/-- arXiv:2510.12952v1, Lemma 2.2 (PDF p. 4): in the Boolean betting market with `n` events, after
`k` two-clause securities (`1 ≤ k < 2ⁿ`) are each bought in quantity `q > 0`, the CLUM cost
`C′` of the resulting state satisfies `C′ − k·q < C₀`. -/
theorem lemma_2_2 (n k : ℕ) (hk1 : 1 ≤ k) (hk : k < 2 ^ n) (F : Fin k → TwoClause n)
    (C0 : ℝ) (hC0 : 0 < C0) (qty : ℝ) (hqty : 0 < qty) :
    cost C0 (boolState F qty) - (k : ℝ) * qty < C0 := by sorry

end LogUtilityMarketMaker
