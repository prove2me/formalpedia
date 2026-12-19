-- Prove2me | Theorems.hex_55.hex_bd.Thm_MixedPB_greedy_first_choice_is_mes_first_choice
-- name    : MixedPB.greedy_first_choice_is_mes_first_choice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:18:26.174633+00:00
-- url     : https://prove2.me/theorems/55bdcca6-775b-5a67-8245-8823e583dae7
-- title:
--   Greedy and MES start with the same project when equal shares suffice
-- statement:
--   Appendix F.3 observes that "at the start of their execution, Greedy and MES select the same projects". This theorem makes the observation precise for the first step.
--
--   Let $I=(B,P,A,c)$ be an instance with $n$ voters. Consider MES with cost satisfaction, started from the empty outcome with equal budgets $B/n$. Let $p$ be a possible first choice of (standard) Greedy, that is, an affordable project with the maximum number of supporters among all affordable projects. Suppose the supporters of $p$ can split its cost equally:
--   $$
--   \frac{c(p)}{|N_p|}\le\frac{B}{n}.
--   $$
--   Then MES can also select $p$ as its first project, at price per unit of satisfaction
--   $$
--   \rho=\frac{1}{|N_p|}.
--   $$
--   That is, $p$ is purchasable, $1/|N_p|$ is the least MES rate of $p$, and no purchasable project has a smaller least rate.
--
--   The equal-share condition cannot be dropped. The companion theorem `greedy_first_choice_unaffordable_for_mes` exhibits an instance where Greedy's first choice is not purchasable for MES, and MES then selects a different project.
--
--   **Formalization Note** The initial MES state is `⟨∅, fun _ => I.budget / n⟩`, and the Greedy choice is `MaxSupportAffordable I I.budget ∅ p`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix F.3 (Effects of Splitting the Budget): 'at the start of their execution, Greedy and MES select the same projects'; Greedy and MES as in Section 2.

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_first_choice_is_mes_first_choice {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (p : P)
    (hgreedy : MaxSupportAffordable I I.budget ∅ p)
    (hpay : I.cost p / ((supporters I p).card : ℝ) ≤ I.budget / n) :
    MESSelects I I.cost ⟨∅, fun _ => I.budget / n⟩ p (1 / ((supporters I p).card : ℝ)) := by sorry

end MixedPB
