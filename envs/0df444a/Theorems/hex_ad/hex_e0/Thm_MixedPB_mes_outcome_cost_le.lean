-- Prove2me | Theorems.hex_ad.hex_e0.Thm_MixedPB_mes_outcome_cost_le
-- name    : MixedPB.mes_outcome_cost_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:54:26.806655+00:00
-- url     : https://prove2.me/theorems/ade06475-38c2-5817-bf51-0e725e209c8f
-- title:
--   MES never overspends: $c(P^*) \le c(P_0) + \sum_i b_i$
-- statement:
--   **MES never overspends.**
--
--   Run the Method of Equal Shares with satisfaction function $\mu$ from a pre-selected set $P_0$ and nonnegative initial voter budgets $b_1,\dots,b_n$, with any tie-breaking, until it stops. The resulting outcome $P^*$ satisfies
--   $$c(P^*)\ \le\ c(P_0)+\sum_{i\in N} b_i .$$
--
--   Every purchase is paid in full out of the supporters' remaining budgets, and budgets never become negative. This is the budget-feasibility fact behind mixed rules: with $\sum_i b_i=B_{\mathrm{MES}}-c(P_0)$ the MES stage stays within $B_{\mathrm{MES}}$. It is also used in the proof of Proposition 10.
--
--   **Formalization Note** `IsMESOutcome I μ P₀ b P*` quantifies over arbitrary terminal MES runs, so the bound holds for every tie-breaking.
-- source:
--   arXiv:2606.23320v2, Section 2 (Method of Equal Shares) and proof of Proposition 10, PDF p. 34

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open scoped BigOperators

namespace MixedPB

/-- MES never overspends: every MES outcome started from `P₀` with nonnegative budgets `b`
costs at most `c(P₀) + ∑ᵢ bᵢ`. -/
theorem mes_outcome_cost_le {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (P₀ : Finset P) (b : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ b i) (Pstar : Finset P) (h : IsMESOutcome I μ P₀ b Pstar) :
    costSet I Pstar ≤ costSet I P₀ + ∑ i, b i := by sorry

end MixedPB
