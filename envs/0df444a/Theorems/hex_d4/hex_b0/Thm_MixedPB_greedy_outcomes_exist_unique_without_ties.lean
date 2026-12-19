-- Prove2me | Theorems.hex_d4.hex_b0.Thm_MixedPB_greedy_outcomes_exist_unique_without_ties
-- name    : MixedPB.greedy_outcomes_exist_unique_without_ties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:44:58.258727+00:00
-- url     : https://prove2.me/theorems/d4b0b28f-7605-5611-8aa0-b235ed8f2a23
-- title:
--   Without ties, Greedy has exactly one outcome
-- statement:
--   Fix an instance $I$, a rule budget $B$ and a pre-selected set $P_0$.
--
--   1. If the supporter counts $|N_p|$ are pairwise distinct, then for each Greedy variant (standard, or with early stopping) there is **exactly one** outcome of $\mathrm{Greedy}(B,P_0)$ on $I$.
--   2. If the values for money
--   $$
--   v(p)=\frac{|N_p|\,\mu(p)}{c(p)}
--   $$
--   are pairwise distinct for a satisfaction function $\mu$, then there is exactly one outcome of the value-for-money Greedy of Section 7.2 started from $P_0$ with budget $B$.
--
--   So, in the absence of ties, each of these Greedy rules is a genuine function
--   $$
--   (I,B,P_0)\mapsto R(I,B,P_0),
--   $$
--   which is what Definition 1 requires of a voting rule. Such rules can therefore be plugged into the deterministic mixed-rule framework without choosing a tie-breaking.
--
--   **Formalization Note** This is the conjunction of the existence theorems for the run relations `IsGreedyOutcome` (both variants) and `IsValueGreedyOutcome` with the uniqueness theorem `greedy_outcomes_unique_without_ties`, phrased with `∃!`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 1 (voting rule), Section 2 (Greedy), Section 3 (early stopping), Section 7.2 (value-for-money Greedy).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

namespace MixedPB

theorem greedy_outcomes_exist_unique_without_ties {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P) :
    ((Function.Injective fun p => (supporters I p).card) →
      ∀ (v : GreedyVariant) (B : ℝ) (P₀ : Finset P), ∃! T, IsGreedyOutcome I v B P₀ T) ∧
    ∀ μ : P → ℝ, Function.Injective (projectValue I μ) →
      ∀ (B : ℝ) (P₀ : Finset P), ∃! T, IsValueGreedyOutcome I μ B P₀ T := by sorry

end MixedPB
