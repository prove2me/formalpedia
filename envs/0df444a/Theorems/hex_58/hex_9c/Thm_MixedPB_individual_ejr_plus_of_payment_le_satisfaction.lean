-- Prove2me | Theorems.hex_58.hex_9c.Thm_MixedPB_individual_ejr_plus_of_payment_le_satisfaction
-- name    : MixedPB.individual_ejr_plus_of_payment_le_satisfaction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:26:14.428602+00:00
-- url     : https://prove2.me/theorems/589c0cd7-9663-528f-a48a-9725fa4aea7f
-- title:
--   Individual $\alpha_M$-budget EJR+ for every pre-allocation with $\pi_i \le c(A_i\cap P_0)$
-- statement:
--   Let MES with cost satisfaction start from a pre-selected set $P_0$ with nonnegative voter budgets $b$, and let $P^*$ be any terminal outcome. Suppose the pre-allocation payments $\pi$ never charge a voter more than the cost of the pre-selected projects they approve:
--
--   $$\pi_i\le c(A_i\cap P_0)\qquad\text{for every voter } i.$$
--
--   Let $\alpha_M=\frac{n}{B}\min_i(\pi_i+b_i)$ be the minimum voter budget share. Then every *single* voter is treated proportionally: for every voter $i$ and every project $p\in A_i\setminus P^*$,
--
--   $$\alpha_M\,\frac{B}{n}\;<\;c(A_i\cap P^*)+c(p).$$
--
--   This is $\alpha_M$-budget EJR+ up to any project restricted to groups of size one. The hypothesis holds for Null, Equal-Split and Value-Based payments, and for MES-Style payments, since every method splits each project's cost among its supporters. So even MES-Style, which can violate $\alpha$-budget EJR up to $k$ projects for larger groups (Proposition 7), never fails an individual voter. The proportionality violations of the source (Appendix B) all need groups of at least two voters.
--
--   **Formalization Note.** Satisfaction is cost satisfaction, $c(A_i\cap S)$ (`costSatisfaction`); the MES run is any terminal run (`IsCostMESOutcome`).
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, arXiv 2606.23320v2: Definitions 7-9 (pre-allocation, minimum voter budget share), Definition 8 (EJR+ up to any project), proof of Theorem 1 (Appendix A.2), Proposition 7 (Appendix B)

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

theorem individual_ejr_plus_of_payment_le_satisfaction {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ Pstar : Finset P) (π b : Fin n → ℝ) (αM : ℝ)
    (hb0 : ∀ i, 0 ≤ b i)
    (hπ : ∀ i, π i ≤ costSatisfaction I i P₀)
    (hmin : IsMinimumVoterBudgetShare I π b αM)
    (hmes : IsCostMESOutcome I P₀ b Pstar) :
    ∀ i, ∀ p ∈ I.approvals i, p ∉ Pstar →
      αM * I.budget / (n : ℝ) < costSatisfaction I i Pstar + I.cost p := by sorry

end MixedPB
