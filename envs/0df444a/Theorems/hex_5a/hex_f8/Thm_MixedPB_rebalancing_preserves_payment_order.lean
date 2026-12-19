-- Prove2me | Theorems.hex_5a.hex_f8.Thm_MixedPB_rebalancing_preserves_payment_order
-- name    : MixedPB.rebalancing_preserves_payment_order
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:25:01.041569+00:00
-- url     : https://prove2.me/theorems/5af8f174-fd6b-58f7-a8e7-a344c942d441
-- title:
--   Rebalancing is order-preserving
-- statement:
--   Rebalancing compensates voters who paid less, but never overcompensates them.
--
--   Let $I$ be a participatory-budgeting instance, let $\alpha\ge0$, let $(\pi_i)_{i\in N}$ be voter payments, and let $(b_i)_{i\in N}$ be a rebalanced budget profile (Definition 7). For any two voters $i,j$ with $\pi_i\le\pi_j$:
--
--   1. voter $i$ receives at least as much MES budget as voter $j$: $b_j\le b_i$;
--   2. the total endowments keep the order of the payments: $\pi_i+b_i\le\pi_j+b_j$.
--
--   So rebalancing makes the endowments "as equal as possible" (Definition 7) in a monotone way. Voters who paid less for the pre-selected projects are topped up first, but never beyond the endowment of a voter who paid more.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Definition 7 (rebalancing: endowments pi_i + b_i as equal as possible) and its water-filling footnote; arXiv 2606.23320v2

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem rebalancing_preserves_payment_order {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (π b : Fin n → ℝ)
    (hb : IsRebalanced I α π b) (i j : Fin n) (hij : π i ≤ π j) :
    b j ≤ b i ∧ π i + b i ≤ π j + b j := by sorry

end MixedPB
