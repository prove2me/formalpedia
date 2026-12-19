-- Prove2me | Theorems.hex_5f.hex_eb.Thm_MixedPB_multiwinner_greedy_welfare_budget_monotone
-- name    : MixedPB.multiwinner_greedy_welfare_budget_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:48:49.521288+00:00
-- url     : https://prove2.me/theorems/5febc8d8-f027-546e-94b5-e386fa45f93d
-- title:
--   In the multiwinner setting, Greedy welfare is budget-monotone and independent of tie-breaking
-- statement:
--   Let $I$ be a **multiwinner** participatory-budgeting instance (Section 7.1 of the source): every project has unit cost, $c(p)=1$, and the total budget is an integer. Let $0\le B\le B'$ be two rule budgets, let $T$ be any outcome of Greedy (standard or with early stopping) with budget $B$, and let $T'$ be any outcome of Greedy (standard or with early stopping) with budget $B'$, both started from the empty set and with arbitrary tie-breaking. Writing $\mathrm{sw}(S)=\sum_{i\in N}c(S\cap A_i)$ for utilitarian welfare,
--
--   1. $\mathrm{sw}(T)\le\mathrm{sw}(T')$, so welfare is monotone in the rule budget; and
--   2. if $B=B'$, then $\mathrm{sw}(T)=\mathrm{sw}(T')$, so welfare depends neither on tie-breaking nor on the Greedy variant.
--
--   The outcomes themselves need not be monotone in the budget or independent of tie-breaking (equally supported projects may be exchanged), but their welfare is.
--
--   **Formalization Note** Runs are `GreedyRun I B v ∅ T` with `v` either variant; welfare is the platform's `welfare`; the multiwinner assumption is `IsMultiwinnerInstance`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Greedy, utilitarian welfare), p. 6 (Greedy with early stopping) and Section 7.1 (multiwinner setting). Budget monotonicity is not studied in the source; supporting extension.

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b7.hex_c3.Def_MixedPB_Multiwinner
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem multiwinner_greedy_welfare_budget_monotone {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hI : IsMultiwinnerInstance I) (v v' : GreedyVariant)
    (B B' : ℝ) (hB : 0 ≤ B) (hBB : B ≤ B')
    (T T' : Finset P) (hT : GreedyRun I B v ∅ T) (hT' : GreedyRun I B' v' ∅ T') :
    welfare I T ≤ welfare I T' ∧ (B = B' → welfare I T = welfare I T') := by sorry

end MixedPB
