-- Prove2me | Theorems.hex_92.hex_97.Thm_MixedPB_mes_style_payment_ge_min_equal_split
-- name    : MixedPB.mes_style_payment_ge_min_equal_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:22:14.922963+00:00
-- url     : https://prove2.me/theorems/92970815-b384-5111-8d73-3b01b9788ca8
-- title:
--   MES-Style payments dominate truncated Equal-Split payments
-- statement:
--   **MES-Style payments dominate truncated Equal-Split payments.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$, project costs $c(p)>0$ and nonempty supporter sets $N_p$. Also fix pre-selected projects $P_0$ and an MES budget $B_{\text{MES}}\ge 0$.
--
--   - Under **Equal-Split**, voter $i$ pays $\pi^{\text{ES}}_i=\sum_{p\in P_0\cap A_i} c(p)/|N_p|$.
--   - Under **MES-Style** (Method 2), every voter starts with budget $B_{\text{MES}}/n$. The projects of $P_0$ are funded one at a time, in an arbitrary order, as if selected by MES with cost satisfaction. If the supporters of a project cannot fully fund it, each of them spends all remaining budget and the rest of the cost is discarded. $\pi^{\text{MS}}_i$ is the total amount voter $i$ paid.
--
--   Then for every processing order and every voter $i$,
--
--   $$
--   \pi^{\text{MS}}_i\ \ge\ \min\Bigl\{\pi^{\text{ES}}_i,\ \frac{B_{\text{MES}}}{n}\Bigr\}.
--   $$
--
--   In the paper's notation, this is $\pi^{\text{MES-Style}}_i\ge\pi^{\text{Equal-Split}'}_i$, the key step in the proof of the third inequality of Proposition 3, $\alpha_{\text{Equal-Split}}\le\alpha_{\text{MES-Style}}$. A voter who has not exhausted the budget $B_{\text{MES}}/n$ has paid at least the fair share $c(p)/|N_p|$ for every supported project in $P_0$.
--
--   **Formalization Note** Uses `IsMESStylePayment` (all processing orders are covered through `MESStyleRun`) and `equalSplitPayment` from the platform definitions.
-- source:
--   arXiv:2606.23320v2, Appendix A, proof of Proposition 3 (third bullet: pi^MES-Style_i >= pi^Equal-Split'_i = min(pi^Equal-Split_i, B_MES/n)); Section 3, Methods 2 and 3

import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

namespace MixedPB

/-- Key step of Proposition 3 (Equal-Split vs MES-Style): for every processing order, each
voter's MES-Style payment is at least the smaller of her Equal-Split payment and her fair share
`B_MES / n` of the MES budget. -/
theorem mes_style_payment_ge_min_equal_split {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_MES : ℝ) (hB : 0 ≤ B_MES) (P₀ : Finset P) (π : Fin n → ℝ)
    (h : IsMESStylePayment I B_MES P₀ π) (i : Fin n) :
    min (equalSplitPayment I P₀ i) (B_MES / n) ≤ π i := by sorry

end MixedPB
