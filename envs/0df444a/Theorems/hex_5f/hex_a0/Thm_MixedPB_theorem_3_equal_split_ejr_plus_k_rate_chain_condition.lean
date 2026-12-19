-- Prove2me | Theorems.hex_5f.hex_a0.Thm_MixedPB_theorem_3_equal_split_ejr_plus_k_rate_chain_condition
-- name    : MixedPB.theorem_3_equal_split_ejr_plus_k_rate_chain_condition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:31:35.120421+00:00
-- url     : https://prove2.me/theorems/5fa06506-9d2f-5937-ad18-cd4575954190
-- title:
--   Theorem 3 up to $k$ projects under a geometric rate-chain condition ($\approx0.726$ for $k=2$)
-- statement:
--   **Theorem 3 up to $k$ projects under a geometric rate-chain condition.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments;
--   - any pre-allocation profile $b$ (Definition 7);
--   - the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Let $P^*$ be the outcome, let $k\ge1$ be an integer, and let $\gamma>0$. Suppose that for every $u>0$ with $ku\le\gamma$ there is an integer $m\ge1$ such that, writing $a=\gamma-(k-1)u$ and $r=1-u/a$,
--   $$
--   a\le r^{\,m-1}\qquad\text{and}\qquad (m+1)\,u\le1-r^{m}. \tag{R}
--   $$
--   Then $P^*$ satisfies $\gamma\,\alpha_E$-budget EJR+ up to $k$ projects. That is, for every nonempty group $N'$ and every set $Q$ of exactly $k$ projects approved by all of $N'$ and not in $P^*$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(Q)>\gamma\,\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--
--   The best $\gamma$ allowed by (R) is $\frac12$ for $k=1$ (with $m=1$; this is optimal), about $0.726$ for $k=2$, about $0.823$ for $k=3$ and about $0.869$ for $k=4$. These improve the earlier factors $1-\frac{\ln 2}{2}\approx0.653$ ($k=2$), $0.787$ ($k=3$) and $0.850$ ($k=4$). The source's Theorem 3 claims the factor $1$ for $k=2$, which is false: the guarantee fails at $703/800$.
--
--   **Formalization Note** In the hypothesis `hC`, $r$ is written out as `1 - u / (γ - (k - 1) * u)`, and $r^{m-1}$ uses natural-number subtraction, which is harmless since $m\ge1$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_equal_split_ejr_plus_k_rate_chain_condition {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) (hγ0 : 0 < γ)
    (hC : ∀ u : ℝ, 0 < u → (k : ℝ) * u ≤ γ →
      ∃ m : ℕ, 1 ≤ m ∧
        γ - ((k : ℝ) - 1) * u ≤ (1 - u / (γ - ((k : ℝ) - 1) * u)) ^ (m - 1) ∧
        ((m : ℝ) + 1) * u ≤ 1 - (1 - u / (γ - ((k : ℝ) - 1) * u)) ^ m) :
    EJRPlusK I (αE * γ) k Pstar := by sorry

end MixedPB
