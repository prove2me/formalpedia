-- Prove2me | Theorems.hex_d7.hex_ae.Thm_MixedPB_bos_funds_project_mes_cannot
-- name    : MixedPB.bos_funds_project_mes_cannot
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:34:03.157806+00:00
-- url     : https://prove2.me/theorems/d7ae3ad0-8f33-592d-8943-ac1b73617fa1
-- title:
--   BOS funds a project that MES never funds
-- statement:
--   Bounded overspending lets BOS fund projects that MES can never fund.
--
--   There is an instance $I$ with $n$ voters and budget $B$ such that, started from $\emptyset$ with equal voter budgets $B/n$:
--   1. MES with cost satisfaction has an outcome, and every MES outcome is empty.
--   2. BOS (Appendix E) with budget $B$ has an outcome, and every BOS outcome selects every project.
--
--   MES funds a project only if its supporters can jointly pay its full cost from their own budgets. BOS instead accepts an $(\alpha,\rho)$-affordable project for some $\alpha\le1$: the supporters pay at least an $\alpha$ fraction of the cost, and the rest is covered by the overall budget. When a single supporter's share falls short of a project's cost but the project fits the budget, BOS buys it and MES does not. This is the non-exhaustiveness of MES that BOS was designed to reduce.
--
--   **Formalization Note** The witness has $3$ voters, budget $3$, and one project of cost $6/5$ approved by voter $1$ only. Voter $1$'s share is $1<6/5$, so MES selects nothing. BOS buys the project with $\alpha=5/6$ and $\rho=1$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Method of Equal Shares with Bounded Overspending) and Section 2 (MES).

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem bos_funds_project_mes_cannot :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsCostMESOutcome I ∅ (fun _ => I.budget / n) Q) ∧
      (∀ Q, IsCostMESOutcome I ∅ (fun _ => I.budget / n) Q → Q = ∅) ∧
      (∃ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q) ∧
      (∀ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q → Q = Finset.univ) := by sorry

end MixedPB
