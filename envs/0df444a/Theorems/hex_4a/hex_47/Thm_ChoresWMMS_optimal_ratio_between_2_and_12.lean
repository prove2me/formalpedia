-- Prove2me | Theorems.hex_4a.hex_47.Thm_ChoresWMMS_optimal_ratio_between_2_and_12
-- name    : ChoresWMMS.optimal_ratio_between_2_and_12
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:31:15.175718+00:00
-- url     : https://prove2.me/theorems/4a4749cc-c8ca-54fb-b190-d32bf87fcb87
-- title:
--   Conclusion: the optimal universal WMMS ratio $\rho^\ast$ for chores satisfies $2\le\rho^\ast\le12$
-- statement:
--   This is the summary statement of the paper's Conclusion (Section 7): the best possible approximation ratio for WMMS with indivisible chores lies between $2$ and $12$.
--
--   Let $\mathcal S$ be the set of all ratios $\rho$ such that every chore-allocation instance has a $\rho$-WMMS allocation. Here an instance has finitely many agents (at least one) with positive weights, finitely many items, and nonnegative additive costs, and a $\rho$-WMMS allocation is one with $v_i(A_i)\le\rho\cdot\mathrm{WMMS}_i$ for every agent $a_i$. The best possible universal ratio is $\rho^\ast=\inf\mathcal S$. Then:
--
--   1. $12\in\mathcal S$: every instance admits a $12$-WMMS allocation (Theorem 3 combined with Theorem 1);
--   2. every $\rho\in\mathcal S$ satisfies $\rho\ge2$ (by Theorem 4, for every $0<\epsilon<1$ some instance admits no allocation better than $(2-\epsilon)$-WMMS);
--   3. consequently
--   $$2\;\le\;\rho^\ast\;\le\;12 .$$
--
--   This is the sentence "we give the first constant-factor approximation algorithm for WMMS in indivisible chores and prove that the best possible approximation ratio is between 2 and 12. Closing this gap remains an intriguing open problem."
--
--   **Formalization Note** Instances are taken with agent type `Fin n` ($n\ge1$) and item type `Fin m`, and $\rho^\ast$ is `sInf` of the set $\mathcal S$. The two halves are the platform goals `ChoresWMMS.exists_twelve_wmms` and `ChoresWMMS.theorem_4`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 7 (Conclusion and Discussion), p. 21: 'In this paper, we give the first constant-factor approximation algorithm for WMMS in indivisible chores and prove that the best possible approximation ratio is between 2 and 12. Closing this gap remains an intriguing open problem.'

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

theorem optimal_ratio_between_2_and_12 :
    (12 : ℝ) ∈ {ρ : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I ρ A} ∧
    (∀ ρ ∈ {ρ : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I ρ A}, 2 ≤ ρ) ∧
    2 ≤ sInf {ρ : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I ρ A} ∧
    sInf {ρ : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I ρ A} ≤ 12 := by sorry

end ChoresWMMS
