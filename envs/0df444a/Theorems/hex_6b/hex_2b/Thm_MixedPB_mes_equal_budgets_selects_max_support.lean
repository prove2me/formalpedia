-- Prove2me | Theorems.hex_6b.hex_2b.Thm_MixedPB_mes_equal_budgets_selects_max_support
-- name    : MixedPB.mes_equal_budgets_selects_max_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:06:41.594435+00:00
-- url     : https://prove2.me/theorems/6b2b43e1-7bb7-5424-821c-73259a5870bf
-- title:
--   MES with equal non-binding budgets selects a maximum-support project
-- statement:
--   While voter budgets are equal and not yet binding, the **Method of Equal Shares** behaves like Greedy: it selects a project of maximum support.
--
--   Let $I$ be a participatory budgeting instance with cost satisfaction ($\mu=c$). Consider an MES state with chosen set $S$ in which every voter has the same remaining budget $\beta$. Let $p\notin S$ be a project of maximum support among the unselected projects whose equal split fits the budget:
--
--   $$
--   \frac{c(p)}{|N_p|}\le\beta .
--   $$
--
--   If MES selects a project $r$ at rate $\rho$ in this state (under any tie-breaking), then
--
--   1. $r$ also has maximum support among the unselected projects, $|N_r|=\max_{q\notin S}|N_q|$, and
--   2. $\rho=1/|N_r|$, so every supporter of $r$ pays exactly $c(r)/|N_r|$.
--
--   This makes precise the remark in Appendix G.4 that "at the start of their execution, Greedy and MES select the same projects, before voters start to exhaust their personal budgets in the latter". At the beginning of MES all voters hold $B_{\mathrm{MES}}/n$. As long as the most popular project can be split equally among its supporters, MES picks a most-supported project, which is a project Greedy may pick as well.
--
--   **Formalization Note** The state is an arbitrary `MESState`, and the selection relation `MESSelects` retains arbitrary tie-breaking.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix G.4 (PDF p. 37): 'at the start of their execution, Greedy and MES select the same projects, before voters start to exhaust their personal budgets in the latter'; MES definition PDF p. 4

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

theorem mes_equal_budgets_selects_max_support {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (s : MESState n P) (β : ℝ) (hβ : ∀ i, s.remaining i = β)
    (p : P) (hpmax : MaxSupportUnselected I s.chosen p)
    (hpaff : I.cost p / ((supporters I p).card : ℝ) ≤ β)
    (r : P) (ρ : ℝ) (hsel : MESSelects I I.cost s r ρ) :
    MaxSupportUnselected I s.chosen r ∧ ρ = 1 / ((supporters I r).card : ℝ) := by sorry

end MixedPB
