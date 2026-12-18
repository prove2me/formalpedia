-- Prove2me | Theorems.hex_7c.hex_2e.Thm_MixedPB_equalSplit_payment_sum
-- name    : MixedPB.equalSplit_payment_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:49:43.451107+00:00
-- url     : https://prove2.me/theorems/7c2e9e71-166f-544a-8d9a-fe6e7adb0203
-- title:
--   Equal-Split payments sum to $c(P_0)$
-- statement:
--   **Equal-Split pays exactly for the pre-selected projects.**
--
--   Let $P_0$ be a set of pre-selected projects. Under the Equal-Split method (Method 3), each supporter of $p\in P_0$ pays an equal share of its cost:
--   $$\pi_i=\sum_{p\in P_0\cap A_i}\frac{c(p)}{|N_p|}.$$
--   Then the payments of all voters add up to exactly the cost of $P_0$:
--   $$\sum_{i\in N}\pi_i=c(P_0).$$
--
--   In particular Equal-Split is a feasible payment profile, and the MES budget left for redistribution after Equal-Split pre-allocation is exactly $B_{\mathrm{MES}}-c(P_0)$, as used throughout the paper.
-- source:
--   arXiv:2606.23320v2, Section 4, Method 3 (Equal-Split)

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

open scoped BigOperators

namespace MixedPB

/-- Equal-Split pays exactly for the pre-selected projects: the Equal-Split payments of all
voters sum to `c(P₀)`. -/
theorem equalSplit_payment_sum {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) :
    ∑ i, equalSplitPayment I P₀ i = costSet I P₀ := by sorry

end MixedPB
