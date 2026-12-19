-- Prove2me | Theorems.hex_bc.hex_81.Thm_MixedPB_rebalanced_profile_is_water_filling
-- name    : MixedPB.rebalanced_profile_is_water_filling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:51:17.593212+00:00
-- url     : https://prove2.me/theorems/bc81516b-a40c-5e40-838f-29326ca916be
-- title:
--   Rebalanced profiles are exactly water filling
-- statement:
--   Every rebalanced budget profile is the water-filling profile. In particular, the rebalancing step of Definition 7 is uniquely determined.
--
--   Let $I$ be a participatory-budgeting instance with total budget $B$ and $n\ge 1$ voters. Let $\alpha\ge 0$ and let $(\pi_i)_{i\in N}$ be real voter payments. Suppose $(b_i)_{i\in N}$ is a rebalanced budget profile, meaning:
--
--   - $b_i\ge 0$ for every voter $i$;
--   - $\sum_i b_i=\alpha B$;
--   - $b$ maximizes the minimum total endowment $\min_i(\pi_i+b_i)$ among all such profiles.
--
--   Then there is a level $L\in\mathbb R$ such that
--   $$
--   b_i=\max\{0,\;L-\pi_i\}\qquad\text{for all } i\in N,
--   $$
--   and $L$ is the minimum total endowment of $b$.
--
--   Combined with the existence of a water-filling profile, this shows that the voter budgets produced by any pre-allocation method are a function of the payments $(\pi_i)$ and $\alpha$ alone. This justifies the paper's description of rebalancing as pouring $\alpha B$ units of water into a bucket whose floor is the bar chart of the payments.
--
--   **Formalization Note** Uses `IsRebalanced` and `IsMinimumEndowment` from `Def_MixedPB_Preallocation`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Definition 7 (rebalancing makes endowments as equal as possible) and its water-filling footnote; arXiv 2606.23320v2

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem rebalanced_profile_is_water_filling {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (π b : Fin n → ℝ)
    (hb : IsRebalanced I α π b) :
    ∃ L : ℝ, (∀ i, b i = max 0 (L - π i)) ∧ IsMinimumEndowment π b L := by sorry

end MixedPB
