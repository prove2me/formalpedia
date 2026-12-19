-- Prove2me | Theorems.hex_c9.hex_fb.Thm_MixedPB_bos_run_properties
-- name    : MixedPB.bos_run_properties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:11:12.40572+00:00
-- url     : https://prove2.me/theorems/c9fb32ba-988a-57ac-975e-b9c3bc6b33b1
-- title:
--   Adapted BOS: feasibility and bounded spending of voter budgets
-- statement:
--   Basic invariants of every run of [adapted BOS](p2m:definition/67e20ec8-5a6f-5783-b8cf-bac283ac8c28) (Appendix E).
--
--   Suppose a run of adapted BOS with budget $B$ starts from nonnegative voter budgets $b$ and selected set $S$, and ends with budgets $b^f$ and outcome $T$. Then:
--
--   1. **Extension:** $S\subseteq T$.
--   2. **Feasibility:** if $c(S)\le B$, then $c(T)\le B$.
--   3. **Budgets stay valid:** $0\le b^f_i\le b_i$ for every voter $i$.
--   4. **Bounded spending of voter budgets:**
--   $$
--   \sum_{i\in N}b_i-\sum_{i\in N}b^f_i\le c(T)-c(S).
--   $$
--
--   The last item is the precise sense in which "the remaining budget does not have to match the sum of voter budgets". Voters are charged at most the cost of what is bought, and part of the cost is discarded when a voter is overcharged. So the voter budgets never run out faster than the remaining budget $B-c(S)$. Started from a pre-allocation profile with $\sum_i b_i=B_{\mathrm{MES}}-c(P_0)$, the voter budgets left at the end are therefore at least $B_{\mathrm{MES}}-c(P^*)$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E 'Adapting Other Rules', paragraph 'Method of Equal Shares with Bounded Overspending' ('Note, that unlike for MES, the remaining budget does not have to match the sum of voter budgets')

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS

open MixedPB

namespace MixedPB

theorem bos_run_properties {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (b bf : Fin n → ℝ) (S T : Finset P)
    (h : BOSRun I B b S bf T) (hb : ∀ i, 0 ≤ b i) :
    S ⊆ T ∧ (costSet I S ≤ B → costSet I T ≤ B) ∧
    (∀ i, 0 ≤ bf i ∧ bf i ≤ b i) ∧
    ∑ i, b i - ∑ i, bf i ≤ costSet I T - costSet I S := by sorry

end MixedPB
