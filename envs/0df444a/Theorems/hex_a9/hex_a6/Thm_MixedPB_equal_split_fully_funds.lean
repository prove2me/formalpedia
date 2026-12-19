-- Prove2me | Theorems.hex_a9.hex_a6.Thm_MixedPB_equal_split_fully_funds
-- name    : MixedPB.equal_split_fully_funds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:07:23.797488+00:00
-- url     : https://prove2.me/theorems/a9a61976-d207-5c0d-9151-c1cfe7a611a0
-- title:
--   Equal-Split payments fully fund the pre-selected projects
-- statement:
--   **Equal-Split pre-allocation fully funds the pre-selected projects.**
--
--   Fix a PB instance with voters $N$, project costs $c(p)>0$, approval sets $A_i$, and nonempty supporter sets $N_p$, and a set $P_0$ of pre-selected projects. Under the Equal-Split method (Method 3), the supporters of each $p\in P_0$ share its cost equally, so voter $i$ pays
--
--   $$
--   \pi_i=\sum_{p\in P_0\cap A_i}\frac{c(p)}{|N_p|}.
--   $$
--
--   Then $\pi_i\ge0$ for every voter, and
--
--   $$
--   \sum_{i\in N}\pi_i=c(P_0).
--   $$
--
--   In particular, the Equal-Split payments satisfy the feasibility requirement of Definition 7 ($\pi_i\ge0$ and $\sum_i\pi_i\le c(P_0)$) with equality, i.e. every pre-selected project is fully paid for. This fact is used in Proposition 3 and in the discussion of Theorem 3.
--
--   **Formalization Note** Uses `equalSplitPayment` and `costSet` from the platform definitions.
-- source:
--   arXiv:2606.23320v2, Section 3, Method 3 (Equal-Split) and Definition 7 (stage 1 feasibility)

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

namespace MixedPB

/-- Equal-Split pre-allocation (Method 3) is feasible and fully funds the pre-selected projects:
every payment is nonnegative and the payments sum to exactly `c(P₀)`. -/
theorem equal_split_fully_funds {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) :
    (∀ i, 0 ≤ equalSplitPayment I P₀ i) ∧ ∑ i, equalSplitPayment I P₀ i = costSet I P₀ := by sorry

end MixedPB
