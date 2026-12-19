-- Prove2me | Theorems.hex_b4.hex_b6.Thm_MixedPB_rebalanced_invariant_of_raising_high_payments
-- name    : MixedPB.rebalanced_invariant_of_raising_high_payments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:50:11.707766+00:00
-- url     : https://prove2.me/theorems/b4b6eb4a-0d89-57b5-b510-86e63653eb72
-- title:
--   Rebalancing ignores raises of payments above the water level
-- statement:
--   **Raising payments that are already at or above the water level does not change the rebalanced budgets.**
--
--   Let $I$ be a participatory-budgeting instance and $\alpha$ a budget share. Let $b$ be the rebalanced budget profile for a payment profile $\pi$ (Definition 7, stage 2), that is, $b\ge0$, $\sum_i b_i=\alpha B$, and $b$ maximizes the minimum endowment $\min_i(\pi_i+b_i)$. Let $L$ be that minimum endowment, the "water level". Let $\pi'$ be another payment profile with
--
--   $$
--   \pi'_i=\pi_i\quad\text{whenever }\pi_i<L,\qquad \pi'_i\ge L\quad\text{whenever }\pi_i\ge L .
--   $$
--
--   Then $b$ is also the rebalanced budget profile for $\pi'$.
--
--   This justifies footnote 6 of Method 2 (MES-Style): "Alternatively, we could fund such projects by overcharging their supporters; this would result in the same voter budgets." When a project cannot be funded, its supporters spend their whole remaining MES budget, so their payment is already at least $B_{\mathrm{MES}}/n\ge L$. Overcharging them only raises payments that are at or above the water level.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Section 3, Definition 7 (rebalancing step) and footnote 6 of Method 2 (MES-Style), PDF p. 7: "Alternatively, we could fund such projects by overcharging their supporters; this would result in the same voter budgets."

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

namespace MixedPB

theorem rebalanced_invariant_of_raising_high_payments {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (π π' b : Fin n → ℝ) (L : ℝ)
    (hb : IsRebalanced I α π b) (hL : IsMinimumEndowment π b L)
    (hlow : ∀ i, π i < L → π' i = π i) (hhigh : ∀ i, L ≤ π i → L ≤ π' i) :
    IsRebalanced I α π' b := by sorry

end MixedPB
