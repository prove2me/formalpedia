-- Prove2me | Theorems.hex_7b.hex_85.Thm_MixedPB_early_stopping_greedy_budget_monotone
-- name    : MixedPB.early_stopping_greedy_budget_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:02:29.990992+00:00
-- url     : https://prove2.me/theorems/7b85cb88-54f1-54b2-b364-b47ea78e9f83
-- title:
--   Early-stopping Greedy is budget-monotone
-- statement:
--   Greedy with early stopping is monotone in the budget.
--
--   Let $I$ be a participatory budgeting instance, $P_0$ a pre-selected set, and $B_1 \le B_2$ budgets. Write $\mathrm{Greedy}^{\mathrm{ES}}(B, P_0)$ for the set of outcomes of Greedy with early stopping (arbitrary tie-breaking) started at $P_0$ with budget $B$. Then:
--
--   1. every outcome at the smaller budget extends to an outcome at the larger budget: for every $T \in \mathrm{Greedy}^{\mathrm{ES}}(B_1, P_0)$ there is $U \in \mathrm{Greedy}^{\mathrm{ES}}(B_2, P_0)$ with $T \subseteq U$;
--   2. every outcome at the larger budget contains an outcome at the smaller budget: for every $U \in \mathrm{Greedy}^{\mathrm{ES}}(B_2, P_0)$ there is $T \in \mathrm{Greedy}^{\mathrm{ES}}(B_1, P_0)$ with $T \subseteq U$.
--
--   Standard Greedy is not monotone in this sense (`MixedPB.standard_greedy_not_budget_monotone`). Budget monotonicity is what makes the Greedy stage of a mixed rule behave predictably as its share $\alpha_G$ grows. Raising the Greedy budget only adds projects to what early-stopping Greedy selects, while standard Greedy may replace a cheap, less supported project with a more expensive, better supported one.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Greedy with early stopping (Section 3, PDF p. 6); Appendix 'Effects of Splitting the Budget'

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

theorem early_stopping_greedy_budget_monotone {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B₁ B₂ : ℝ) (hB : B₁ ≤ B₂) (P₀ : Finset P) :
    (∀ T, IsGreedyOutcome I .earlyStopping B₁ P₀ T →
      ∃ U, IsGreedyOutcome I .earlyStopping B₂ P₀ U ∧ T ⊆ U) ∧
    (∀ U, IsGreedyOutcome I .earlyStopping B₂ P₀ U →
      ∃ T, IsGreedyOutcome I .earlyStopping B₁ P₀ T ∧ T ⊆ U) := by sorry

end MixedPB
