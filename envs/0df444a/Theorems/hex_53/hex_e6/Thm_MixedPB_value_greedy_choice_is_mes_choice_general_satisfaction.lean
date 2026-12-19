-- Prove2me | Theorems.hex_53.hex_e6.Thm_MixedPB_value_greedy_choice_is_mes_choice_general_satisfaction
-- name    : MixedPB.value_greedy_choice_is_mes_choice_general_satisfaction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:37:52.162208+00:00
-- url     : https://prove2.me/theorems/53e61934-7997-5edc-a358-737969e1c248
-- title:
--   MES and Value-Greedy start alike when equal shares suffice
-- statement:
--   For general satisfaction functions (Section 7.2), MES and Value-Greedy make the same first choice whenever equal cost shares are affordable.
--
--   Let $\mu$ be a positive satisfaction function, and let $v(q)=|N_q|\,\mu(q)/c(q)$ be the value for money of project $q$. Consider MES with satisfaction $\mu$, started from $\emptyset$ with equal budgets $B/n$. Let $p$ maximize $v$ among all projects that fit into the budget, so that $p$ is a possible first choice of Value-Greedy. Suppose
--   $$
--   \frac{c(p)}{|N_p|}\le\frac{B}{n}.
--   $$
--   Then MES can select $p$ as its first project, at price per unit of satisfaction
--   $$
--   \rho=\frac{1}{v(p)}=\frac{c(p)}{|N_p|\,\mu(p)}.
--   $$
--
--   For $\mu=c$ this is the statement that Greedy and MES start with the same project when equal shares suffice. The theorem extends the Appendix F.3 observation to the general satisfaction model of Section 7.2.
--
--   **Formalization Note** The MES rule is `MESSelects I μ ⟨∅, fun _ => I.budget / n⟩`, and positivity is `∀ p, 0 < μ p`. Affordability of $p$ itself follows from the equal-share condition, so it is not assumed.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.2 (General Satisfaction Functions: Greedy by value for money, MES with rho(p)) and Appendix F.3.

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem value_greedy_choice_is_mes_choice_general_satisfaction {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 < μ p) (p : P)
    (hmax : ∀ q, AffordableAt I I.budget ∅ q → projectValue I μ q ≤ projectValue I μ p)
    (hpay : I.cost p / ((supporters I p).card : ℝ) ≤ I.budget / n) :
    MESSelects I μ ⟨∅, fun _ => I.budget / n⟩ p (1 / projectValue I μ p) := by sorry

end MixedPB
