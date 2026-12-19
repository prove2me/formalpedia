-- Prove2me | Theorems.hex_6f.hex_1e.Thm_MixedPB_trivial_adaptation_voting_rule
-- name    : MixedPB.trivial_adaptation_voting_rule
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:18:47.130131+00:00
-- url     : https://prove2.me/theorems/6f1e26aa-3aab-5385-92a1-ef57c80afb99
-- title:
--   Trivial adaptation of a standard rule is a voting rule
-- statement:
--   The **trivial adaptation** of a standard voting rule to the mixed framework (Section 3) is a voting rule, and its spending loses exactly the cost of the re-selected projects.
--
--   Let $R$ be a rule of the standard setting: for every instance $I$ and budget $B\ge 0$, the outcome $R(I,B,\emptyset)$ satisfies $c(R(I,B,\emptyset))\le B$. Its trivial adaptation is
--
--   $$
--   R'(I,B,P_0)=P_0\cup R\bigl(I,\;B-c(P_0),\;\emptyset\bigr),
--   $$
--
--   that is, $R$ "runs on the full project set with the remaining budget, and its output is combined with the pre-selected projects". Then:
--
--   1. $R'$ is a voting rule in the sense of Definition 1: for every admissible input ($0<B\le B_I$, $c(P_0)\le B$), the outcome contains $P_0$ and costs at most $B$;
--   2. for all $I,B,P_0$, writing $X=R(I,B-c(P_0),\emptyset)$,
--   $$
--   c\bigl(R'(I,B,P_0)\bigr)=c(P_0)+c(X)-c(P_0\cap X).
--   $$
--
--   Part 2 quantifies the paper's warning that "the rule may re-select projects that are already in $P_0$, potentially leaving large portions of the budget unspent". The budget $c(P_0\cap X)$ spent by $R$ on re-selected projects is lost.
--
--   **Formalization Note** The adaptation is written as the anonymous function `fun I B P₀ => P₀ ∪ R I (B - costSet I P₀) ∅`, so no auxiliary definition is needed.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Section 3 (PDF pp. 5-6): trivial adaptation R(I,B,P0) = P0 ∪ R(I, B - c(P0), ∅), and Definition 1 (voting rule)

import Definitions.hex_b5.hex_ff.Def_MixedPB_VotingRule

set_option autoImplicit false

namespace MixedPB

theorem trivial_adaptation_voting_rule {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (R : VotingRule n P)
    (hR : ∀ (I : Instance n P) (B : ℝ), 0 ≤ B → costSet I (R I B ∅) ≤ B) :
    IsVotingRule (fun I B P₀ => P₀ ∪ R I (B - costSet I P₀) ∅) ∧
    ∀ (I : Instance n P) (B : ℝ) (P₀ : Finset P),
      costSet I (P₀ ∪ R I (B - costSet I P₀) ∅) =
        costSet I P₀ + costSet I (R I (B - costSet I P₀) ∅) -
          costSet I (P₀ ∩ R I (B - costSet I P₀) ∅) := by sorry

end MixedPB
