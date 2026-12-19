-- Prove2me | Theorems.hex_74.hex_2b.Thm_MixedPB_equal_split_ejr1_single_unselected_project
-- name    : MixedPB.equal_split_ejr1_single_unselected_project
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:02:58.673394+00:00
-- url     : https://prove2.me/theorems/742bdc19-d841-5143-ac98-05dd1399da60
-- title:
--   Equal-Split EJR1 violations need two unselected projects
-- statement:
--   **EJR up to one project for Equal-Split can only fail through two or more unselected projects.**
--
--   Let $P_0$ be any pre-selected set. Run MES with cost satisfaction from $P_0$, using:
--
--   1. Equal-Split payments $\pi$ for $P_0$;
--   2. a pre-allocation profile $b$ with some available share $\alpha$ (Definition 7);
--   3. the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Let $P^*$ be the outcome. Let $N'$ be a nonempty group of voters and $T$ a set of projects approved by every voter of $N'$, with
--   $$
--   c(T)\le\alpha_E\,\frac{|N'|\,B}{n}.
--   $$
--   Suppose exactly one project of $T$ is not selected, that is, $T\setminus P^*=\{q\}$. Then some voter $i\in N'$ satisfies
--   $$
--   c(T)\;<\;c(A_i\cap P^*)+c(q).
--   $$
--
--   Since $q\in A_i\setminus P^*$, the pair $(N',T)$ cannot witness a violation of $\alpha_E$-budget EJR up to one project (Definition 14). So every such violation, for example the one in Proposition 8, has at least two unselected projects in $T$. The pre-selected set need not come from Greedy.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 14 (EJR up to one project) and the MES argument of Theorem 3 (Appendix B); explains the shape of Proposition 8.

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem equal_split_ejr1_single_unselected_project {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (N' : Finset (Fin n)) (T : Finset P) (hcoh : IsCohesive I αE N' T)
    (q : P) (hq : T \ Pstar = {q}) :
    ∃ i ∈ N', costSet I T < costSatisfaction I i Pstar + I.cost q := by sorry

end MixedPB
