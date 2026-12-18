-- Prove2me | Theorems.hex_4f.hex_e5.Thm_MixedPB_rebalanced_endowment_eq_min
-- name    : MixedPB.rebalanced_endowment_eq_min
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:43:05.000935+00:00
-- url     : https://prove2.me/theorems/4fe5a088-9b0f-5d77-b0f4-74cd24313634
-- title:
--   Water-filling: positive rebalanced budgets attain the minimum endowment
-- statement:
--   **Water-filling property of rebalanced budgets.**
--
--   Let $\pi\in\mathbb R^n$ be a payment profile and $\alpha\ge0$. Let $b$ be a *rebalanced* voter-budget profile: $b\ge0$ with $\sum_i b_i=\alpha B$, chosen to maximize the minimum endowment
--   $$L=\min_{i\in N}\,(\pi_i+b_i)$$
--   among all such profiles. Then every voter who receives a positive budget attains the minimum:
--   $$b_i>0\ \Longrightarrow\ \pi_i+b_i=L .$$
--
--   This is the step "$\pi_i+b_i=\alpha_M B/n$ as $b_i>0$, from the definition of a pre-allocation method" used in the proof of Proposition 10. It shows that the rebalancing step is water-filling: the budget $\alpha B$ is poured onto the voters with the smallest payments until their endowments level out.
--
--   **Formalization Note** `IsRebalanced` records that $b$ is a budget profile and maximizes the minimum endowment; `IsMinimumEndowment π b L` states that $L$ is that minimum.
-- source:
--   arXiv:2606.23320v2, Definition 7 (rebalancing) and the proof of Proposition 10, PDF p. 34 ('as b_i > 0, from the definition of a pre-allocation method')

import Definitions.hex_c0.hex_5b.Def_MixedPB_Preallocation

set_option autoImplicit false

namespace MixedPB

/-- Water-filling property of a rebalanced voter-budget profile: every voter who receives
a positive budget attains the minimum endowment. -/
theorem rebalanced_endowment_eq_min {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (π b : Fin n → ℝ) (L : ℝ)
    (hreb : IsRebalanced I α π b) (hL : IsMinimumEndowment π b L)
    (i : Fin n) (hi : 0 < b i) : π i + b i = L := by sorry

end MixedPB
