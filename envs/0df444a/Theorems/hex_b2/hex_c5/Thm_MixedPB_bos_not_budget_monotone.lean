-- Prove2me | Theorems.hex_b2.hex_c5.Thm_MixedPB_bos_not_budget_monotone
-- name    : MixedPB.bos_not_budget_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:26:14.817893+00:00
-- url     : https://prove2.me/theorems/b2c5ee2c-516d-54f3-ba41-905e7cd4238a
-- title:
--   BOS is not budget-monotone
-- statement:
--   BOS, the Method of Equal Shares with Bounded Overspending (Appendix E), is not budget-monotone, for every tie-breaking. Here BOS runs with budget $B$ and equal initial voter budgets $B/n$.
--
--   There are an instance $I$ with $n$ voters and two projects, budgets $B_1\le B_2$, and a BOS outcome $T$ for budget $B_1$ (from $\emptyset$, voter budgets $B_1/n$) such that no BOS outcome $U$ for budget $B_2$ (voter budgets $B_2/n$) satisfies $T\subseteq U$.
--
--   Under the small budget, the popular expensive project does not fit, and BOS buys a niche project, overspending relative to its supporter's share. Under the larger budget, the popular project fits and has a much better (smaller) ratio $\rho/\alpha$, so BOS buys it first, after which the niche project no longer fits. The same phenomenon holds for Greedy, Sequential Phragmén, Greedy-CC, Value-Greedy, and MES.
--
--   **Formalization Note** The witness has $3$ voters and projects $y$ (cost $3$, approved by all) and $x$ (cost $6/5$, approved by voter $1$), with $B_1=6/5$ and $B_2=3$. The outcome is $\{x\}$ at $B_1$, and every outcome is $\{y\}$ at $B_2$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Method of Equal Shares with Bounded Overspending); companion of standard_greedy_not_budget_monotone.

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem bos_not_budget_monotone : ∃ (n : ℕ) (I : Instance n (Fin 2)) (B₁ B₂ : ℝ) (T : Finset (Fin 2)),
    B₁ ≤ B₂ ∧ IsBOSOutcome I B₁ (fun _ => B₁ / n) ∅ T ∧
      ∀ U, IsBOSOutcome I B₂ (fun _ => B₂ / n) ∅ U → ¬ T ⊆ U := by sorry

end MixedPB
