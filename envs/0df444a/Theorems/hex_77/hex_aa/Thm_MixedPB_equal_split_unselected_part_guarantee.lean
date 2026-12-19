-- Prove2me | Theorems.hex_77.hex_aa.Thm_MixedPB_equal_split_unselected_part_guarantee
-- name    : MixedPB.equal_split_unselected_part_guarantee
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:10:37.793571+00:00
-- url     : https://prove2.me/theorems/77aa976a-7691-5e23-9d6d-a5110e2a3cbe
-- title:
--   Equal-Split: a cohesive group with unmet demand has a member satisfied outside it
-- statement:
--   **A cohesive group with unmet demand has a member satisfied outside its demand (Equal-Split, any pre-selection).**
--
--   Let $P_0$ be any pre-selected set. Run MES with cost satisfaction from $P_0$, using:
--
--   1. Equal-Split payments $\pi$ for $P_0$;
--   2. a pre-allocation profile $b$ with some available share $\alpha$ (Definition 7);
--   3. the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Let $P^*$ be the outcome. Let $N'$ be a nonempty group of voters and $T$ a set of projects approved by every voter of $N'$ with
--   $$
--   c(T)\le\alpha_E\,\frac{|N'|\,B}{n},
--   $$
--   and suppose that $T\not\subseteq P^*$. Then some voter $i\in N'$ satisfies
--   $$
--   c(T)\;<\;c(A_i\cap P^*)+c(T\setminus P^*).
--   $$
--   Since $c(A_i\cap P^*)\ge c(T\cap P^*)$, this says exactly that some member of $N'$ approves a selected project outside $T$.
--
--   This generalizes the single-project case $T\setminus P^*=\{q\}$. Taking $Q=T\setminus P^*$ in Definition 15 gives a consequence: a pair $(N',T)$ with $1\le|T\setminus P^*|\le k$ never witnesses a violation of $\alpha_E$-budget EJR up to $k$ projects. So every such violation, for example those behind Theorem 4 and Proposition 8, has at least $k+1$ unselected projects in $T$. The pre-selected set need not come from Greedy.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, arXiv:2606.23320v2 (2026): Definitions 7, 9, 12, 15 and Theorem 4 / Proposition 8 (Appendix B); generalizes the T minus P* = {q} case

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

namespace MixedPB

theorem equal_split_unselected_part_guarantee {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (N' : Finset (Fin n)) (T : Finset P) (hcoh : IsCohesive I αE N' T)
    (hT : (T \ Pstar).Nonempty) :
    ∃ i ∈ N', costSet I T < costSatisfaction I i Pstar + costSet I (T \ Pstar) := by sorry

end MixedPB
