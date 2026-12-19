-- Prove2me | Theorems.hex_49.hex_d5.Thm_MixedPB_mes_style_payment_le_satisfaction
-- name    : MixedPB.mes_style_payment_le_satisfaction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:28:45.867214+00:00
-- url     : https://prove2.me/theorems/49d5cab9-f6ed-58e8-ace2-221afb700c5b
-- title:
--   MES-Style payments: $\pi_i \le c(A_i\cap P_0)$
-- statement:
--   Let $\pi$ be the voter payments of the MES-Style pre-allocation method (Method 2), for any processing order of the pre-selected set $P_0$ and any MES budget $B_{MES}\ge 0$. Then no voter pays more than the total cost of the pre-selected projects they approve:
--
--   $$\pi_i\;\le\;c(A_i\cap P_0)\qquad\text{for every voter } i.$$
--
--   In each MES-Style step only supporters of the processed project pay, and each pays at most the project's cost. When the project is affordable, the payments $\min(r_i,\rho\,c(p))$ are nonnegative and sum to $c(p)$. When it is not, the supporters' remaining budgets sum to less than $c(p)$. Combined with [the individual guarantee](p2m:theorem/589c0cd7-9663-528f-a48a-9725fa4aea7f), MES-Style pre-allocation always gives each single voter $\alpha^{MES\text{-}Style}$-budget EJR+, although it can violate EJR up to $k$ projects for groups (Proposition 7).
--
--   **Formalization Note.** $c(A_i\cap P_0)$ is `costSatisfaction I i P₀`; $B_{MES}\ge0$ keeps the initial per-voter budgets $B_{MES}/n$ nonnegative.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, arXiv 2606.23320v2: Method 2 (MES-Style pre-allocation, Section 4), Proposition 7 (Appendix B)

import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle

set_option autoImplicit false

namespace MixedPB

theorem mes_style_payment_le_satisfaction {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_MES : ℝ) (hB : 0 ≤ B_MES) (P₀ : Finset P) (π : Fin n → ℝ)
    (h : IsMESStylePayment I B_MES P₀ π) :
    ∀ i, π i ≤ costSatisfaction I i P₀ := by sorry

end MixedPB
