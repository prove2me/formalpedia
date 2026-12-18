-- Prove2me | Theorems.hex_cd.hex_52.Thm_MixedPB_mixed_execution_feasible
-- name    : MixedPB.mixed_execution_feasible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:32:58.691853+00:00
-- url     : https://prove2.me/theorems/cd52e96a-af0f-5f49-83ff-82f0b0ce4f49
-- title:
--   A mixed voting rule retains its input and respects its last budget
-- statement:
--   **A mixed voting rule is feasible.**
--
--   Let $\mathcal R=[R_1,\dots,R_m]$ be a mixed voting rule with budgets $0<B_1\le\dots\le B_m\le B$, where every $R_k$ is a voting rule (Definition 1). Run it from a set $P_0$ with $c(P_0)\le B_1$. That is, $R_1$ receives $P_0$, and each subsequent $R_k$ receives the output of $R_{k-1}$ and budget $B_k$. The final outcome $P^*$ satisfies
--   $$P_0\subseteq P^*\qquad\text{and}\qquad c(P^*)\le B_m .$$
--
--   This is why a mixed rule is itself a voting rule: each stage receives an admissible input. Its input fits into the previous budget, which is at most its own, and each stage keeps its input and respects its budget. In particular the final outcome is feasible for the instance budget $B$.
--
--   **Formalization Note** `IsMixedExecution` packages the matching lengths, the budget schedule (positive, at most $B$, nondecreasing), that every rule is a voting rule, $c(P_0)\le B_1$, and the stage-by-stage run.
-- source:
--   arXiv:2606.23320v2, Section 3, Definitions 1-2 (voting rules and mixed voting rules)

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

/-- A mixed voting rule behaves like a voting rule: every mixed execution retains the input
set and its outcome fits into the last (largest) rule budget. -/
theorem mixed_execution_feasible {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
    (P₀ Pstar : Finset P) (h : IsMixedExecution I rules budgets P₀ Pstar) :
    P₀ ⊆ Pstar ∧ ∀ B, budgets.getLast? = some B → costSet I Pstar ≤ B := by sorry

end MixedPB
