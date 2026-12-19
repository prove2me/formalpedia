-- Prove2me | Theorems.hex_c6.hex_c8.Thm_MixedPB_mes_style_payment_feasible
-- name    : MixedPB.mes_style_payment_feasible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:27:08.884375+00:00
-- url     : https://prove2.me/theorems/c6c85cfd-8516-5d7a-9f06-9adb745b0d39
-- title:
--   MES-Style payments are feasible
-- statement:
--   **MES-Style payments are feasible.**
--
--   Let $I$ be a participatory-budgeting instance with $n$ voters and project costs $c(p)>0$, let $B_{\mathrm{MES}}\ge 0$ be the MES budget, and let $P_0$ be a set of projects. Suppose $\pi=(\pi_1,\dots,\pi_n)$ is an MES-Style payment vector for $P_0$: it arises by starting every voter with budget $B_{\mathrm{MES}}/n$ and processing the projects of $P_0$ one at a time, where a project $p$ is either funded at the least equal-share rate $\rho$ (each supporter $i$ pays $\min(r_i,\rho\, c(p))$ out of their remaining money $r_i$, these payments summing to $c(p)$) or, if the supporters cannot afford $p$, all supporters pay their entire remaining money. Then $\pi$ is a feasible payment profile for $P_0$:
--
--   $$
--   \pi_i \ge 0 \quad\text{for every voter } i, \qquad \sum_{i=1}^n \pi_i \le c(P_0)=\sum_{p\in P_0} c(p).
--   $$
--
--   This is the feasibility requirement in the definition of a preallocation, so it shows that MES-Style payments can be used as the preallocated payments $\pi$ in the mixed rules of the paper.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (mission source), Section 3: MES-Style preallocation (Definition of MES-Style payments) together with the feasibility condition of a preallocation (π ≥ 0, Σπ ≤ c(P₀)).

import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

namespace MixedPB

theorem mes_style_payment_feasible {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_MES : ℝ) (hB : 0 ≤ B_MES) (P₀ : Finset P) (π : Fin n → ℝ)
    (h : IsMESStylePayment I B_MES P₀ π) : PaymentFeasible I P₀ π := by sorry

end MixedPB
