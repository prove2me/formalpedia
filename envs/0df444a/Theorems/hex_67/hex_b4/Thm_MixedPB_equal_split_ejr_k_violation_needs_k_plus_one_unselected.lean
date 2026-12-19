-- Prove2me | Theorems.hex_67.hex_b4.Thm_MixedPB_equal_split_ejr_k_violation_needs_k_plus_one_unselected
-- name    : MixedPB.equal_split_ejr_k_violation_needs_k_plus_one_unselected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:13:19.231721+00:00
-- url     : https://prove2.me/theorems/67b4138e-e7f8-5ef7-9fb1-f2bc7bd31999
-- title:
--   Equal-Split: EJR up to k fails only through k+1 unselected projects
-- statement:
--   **EJR up to $k$ projects under Equal-Split can only fail through at least $k+1$ unselected projects.**
--
--   Let $P_0$ be any pre-selected set. Run MES with cost satisfaction from $P_0$, using Equal-Split payments $\pi$, a pre-allocation profile $b$ (Definition 7), and the resulting minimum voter budget share $\alpha_E$ (Definition 9). Let $P^*$ be the outcome, and let $k\ge1$.
--
--   Let $(N',T)$ be $\alpha_E$-cohesive (Definition 12): $N'$ is nonempty, every voter of $N'$ approves every project of $T$, and
--   $$
--   c(T)\le\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--   If $|T\setminus P^*|\le k$, then the condition of Definition 15 holds for $(N',T)$. Either
--   $$
--   |T\cap P^*|>|T|-k,
--   $$
--   or some $i\in N'$ and some set $Q$ of at most $k$ projects in $A_i\setminus P^*$ satisfy
--   $$
--   c(T)<c(A_i\cap P^*)+c(Q).
--   $$
--
--   Consequently, every witness $(N',T)$ of a violation of $\alpha_E$-budget EJR up to $k$ projects by Equal-Split MES has $|T\setminus P^*|\ge k+1$. This holds for every pre-selected set and every MES tie-breaking. It is the EJR-up-to-$k$ form of the fact that a cohesive group with unmet demand always has a member satisfied outside that demand.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, arXiv:2606.23320v2 (2026): Definitions 9, 12, 15 (EJR up to k projects), Theorem 4

import Theorems.hex_77.hex_aa.Thm_MixedPB_equal_split_unselected_part_guarantee

set_option autoImplicit false

namespace MixedPB

theorem equal_split_ejr_k_violation_needs_k_plus_one_unselected
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 1 ≤ k)
    (N' : Finset (Fin n)) (T : Finset P) (hcoh : IsCohesive I αE N' T)
    (hTk : (T \ Pstar).card ≤ k) :
    ((T.card : ℤ) - k < ((T ∩ Pstar).card : ℤ)) ∨
      ∃ i ∈ N', ∃ Q : Finset P,
        Q ⊆ I.approvals i \ Pstar ∧ Q.card ≤ k ∧
          costSet I T < costSatisfaction I i Pstar + costSet I Q := by sorry

end MixedPB
