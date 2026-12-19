-- Prove2me | Theorems.hex_4a.hex_87.Thm_MixedPB_theorem_3_ejr_plus_k_combined_group_criterion
-- name    : MixedPB.theorem_3_ejr_plus_k_combined_group_criterion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:17:12.771799+00:00
-- url     : https://prove2.me/theorems/4a875d57-54ee-5fe3-9e13-fc2631516ef9
-- title:
--   Theorem 3 up to $k$ projects: combined threshold/peeling criterion for groups of size $g$
-- statement:
--   **Theorem 3 up to $k$ projects: combined criterion for groups of a fixed size.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments;
--   - any pre-allocation profile $b$ (Definition 7);
--   - the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Let $P^*$ be the outcome, $k\ge1$ an integer, and $N'$ a group of $g=|N'|\ge2$ voters. Let $\gamma$ be a real number such that, for every $c>0$ with $kc\le\gamma g$, writing $a=\gamma g-(k-1)c$, at least one of the following holds:
--   $$
--   a\le\frac{g+1}{2},\qquad c\le\sum_{s=2}^{g}\max\Bigl(0,\frac{s-a}{s-1}\Bigr),\qquad a-\frac{g-a}{g-1}\le c. \tag{D$'_k$}
--   $$
--   Then for every set $Q$ of exactly $k$ projects that every member of $N'$ approves and none of which is in $P^*$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(Q)\;>\;\gamma\,\alpha_E\,\frac{g\,B}{n}.
--   $$
--
--   The first alternative comes from the MES rate-threshold potential and the other two from discrete peeling. For $k=1$ the first alternative alone gives the exact factor $\frac{g+1}{2g}$. For $k=2$ the largest admissible $\gamma$ is $5/6$ for $g=3$, about $0.813$ for $g=4$, about $0.715$ for $g=10$ and about $0.659$ for $g=100$. These are larger than the factors from peeling alone, and they decrease to $1-\frac{\ln2}{2}\approx0.653$ as $g\to\infty$. For $k\ge3$ the first alternative does not change the constants.
--
--   **Formalization Note** The variable $c$ stands for $c(q)/L$, where $q$ is a cheapest project of $Q$ and $L$ the minimum endowment. The sum is written as $\sum_{j=0}^{g-2}\max\bigl(0,(j+2-a)/(j+1)\bigr)$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem theorem_3_ejr_plus_k_combined_group_criterion {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 1 ≤ k) (N' : Finset (Fin n)) (hg2 : 2 ≤ N'.card) (γ : ℝ)
    (hcrit : ∀ c a : ℝ, 0 < c → (k : ℝ) * c ≤ γ * (N'.card : ℝ) →
      a = γ * (N'.card : ℝ) - ((k : ℝ) - 1) * c →
      a ≤ ((N'.card : ℝ) + 1) / 2 ∨ c ≤ ∑ j ∈ Finset.range (N'.card - 1), max 0 (((j : ℝ) + 2 - a) / ((j : ℝ) + 1)) ∨
      a - ((N'.card : ℝ) - a) / ((N'.card : ℝ) - 1) ≤ c)
    (Q : Finset P) (hQ : Q ⊆ commonApproved I N' \ Pstar) (hQc : Q.card = k) :
    ∃ i ∈ N', αE * γ * (N'.card : ℝ) * I.budget / (n : ℝ) <
      costSatisfaction I i Pstar + costSet I Q := by sorry

end MixedPB
