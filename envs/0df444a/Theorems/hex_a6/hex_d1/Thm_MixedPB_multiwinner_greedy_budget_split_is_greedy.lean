-- Prove2me | Theorems.hex_a6.hex_d1.Thm_MixedPB_multiwinner_greedy_budget_split_is_greedy
-- name    : MixedPB.multiwinner_greedy_budget_split_is_greedy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:40:08.889555+00:00
-- url     : https://prove2.me/theorems/a6d19740-9543-5d1d-8cc4-78edeeef892a
-- title:
--   Multiwinner: mixing Greedy with Greedy is Greedy
-- statement:
--   In multiwinner instances, splitting the budget between two standard Greedy stages never changes the outcome.
--
--   Let $I$ be an approval-based multiwinner instance: every project has cost $1$ and the budget is an integer. Let $B_1 \le B_2$ be budgets and write $\mathrm{Greedy}(B, S)$ for the set of outcomes of standard Greedy (arbitrary tie-breaking) started at $S$ with budget $B$. For every pre-selected set $P_0$ and every set $P^*$,
--   $$
--   P^* \in \mathrm{Greedy}(B_2, P_0) \iff \exists\, T \in \mathrm{Greedy}(B_1, P_0) \text{ with } P^* \in \mathrm{Greedy}(B_2, T).
--   $$
--
--   In general PB instances the mixed rule $[\mathrm{Greedy}, \mathrm{Greedy}]$ can differ from Greedy, and lose welfare, when the first stage is the exhaustive standard Greedy. The paper discusses this effect in its appendix on splitting the budget (see `MixedPB.greedy_greedy_budget_split_loses_large_project`). The paper also notes that the two Greedy variants coincide on multiwinner instances. So in the multiwinner setting the budget-splitting effect disappears even for standard Greedy: mixing Greedy with itself is exactly Greedy.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.1 (the two Greedy variants are equivalent in the multiwinner setting) combined with Appendix 'Effects of Splitting the Budget', paragraph 'Mixing Greedy with Itself'

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b7.hex_c3.Def_MixedPB_Multiwinner

set_option autoImplicit false

namespace MixedPB

theorem multiwinner_greedy_budget_split_is_greedy {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hI : IsMultiwinnerInstance I) (B₁ B₂ : ℝ) (hB : B₁ ≤ B₂)
    (P₀ Pstar : Finset P) :
    IsGreedyOutcome I .standard B₂ P₀ Pstar ↔
      ∃ T, IsGreedyOutcome I .standard B₁ P₀ T ∧
        IsGreedyOutcome I .standard B₂ T Pstar := by sorry

end MixedPB
