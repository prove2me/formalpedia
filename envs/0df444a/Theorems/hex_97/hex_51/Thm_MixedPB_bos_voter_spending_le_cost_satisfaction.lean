-- Prove2me | Theorems.hex_97.hex_51.Thm_MixedPB_bos_voter_spending_le_cost_satisfaction
-- name    : MixedPB.bos_voter_spending_le_cost_satisfaction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:40:50.381244+00:00
-- url     : https://prove2.me/theorems/97517113-a2bd-5c1f-b0a7-6eb8f348cec6
-- title:
--   BOS: a voter is charged at most the cost of the new projects they approve
-- statement:
--   This lemma tracks each voter's budget in the Method of Equal Shares with Bounded Overspending (BOS), adapted to pre-selected projects as in Appendix E.
--
--   Consider a BOS run with total budget $B$. It starts from nonnegative voter budgets $(b_i)_{i\in N}$, for example those computed by a pre-allocation method, and a selected set $S$. It ends with voter budgets $(b^f_i)_{i\in N}$ and outcome $T\supseteq S$. Then for every voter $i$,
--
--   $$
--   0\;\le\; b^f_i\;\le\; b_i \qquad\text{and}\qquad b_i-b^f_i\;\le\; c\big((T\setminus S)\cap A_i\big).
--   $$
--
--   In words, voter budgets stay nonnegative and never grow, and the total amount a voter is charged is at most the total cost of the newly selected projects they approve.
--
--   The second bound holds even though BOS lets a project be $(\alpha,\rho)$-affordable while charging each supporter the full share $\rho\cdot c(p)$, which can exceed the fraction $\alpha$ of the cost that was used in the affordability test. A single voter's charge for a project is still never more than that project's cost. This is the per-voter counterpart of the fact that a BOS step charges its supporters at most $c(p)$ in total.
--
--   **Formalization Note** The run relation is `BOSRun` from the definition module `Def_MixedPB_BOS`, and $c((T\setminus S)\cap A_i)$ is `costSatisfaction I i (T \ S)`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Method of Equal Shares with Bounded Overspending paragraph: voter budgets updated to b_i = max(0, b_i - rho c(p)))

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem bos_voter_spending_le_cost_satisfaction {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (S : Finset P)
    (bf : Fin n → ℝ) (T : Finset P) (h : BOSRun I B b S bf T) (i : Fin n) :
    0 ≤ bf i ∧ bf i ≤ b i ∧ b i - bf i ≤ costSatisfaction I i (T \ S) := by sorry

end MixedPB
