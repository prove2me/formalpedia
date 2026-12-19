-- Prove2me | Theorems.hex_59.hex_0f.Thm_MixedPB_mixed_execution_representation_monotone
-- name    : MixedPB.mixed_execution_representation_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:45:27.572999+00:00
-- url     : https://prove2.me/theorems/590fdce2-8d59-52d3-be96-3e94b1afcce2
-- title:
--   Representation only grows along a mixed execution
-- statement:
--   Consider a mixed voting rule (Definition 2 of the source) executed on an instance $I$: a sequence of voting rules $R_1,\dots,R_k$ with nondecreasing rule budgets $B_1\le\dots\le B_k\le B$, started from a pre-selected set $P_0$ and producing the final outcome $P^*$. Let $(R,B_R)$ be any stage of this execution, with input $P^{\mathrm{pre}}$ and output $P^{\mathrm{post}}=R(I,B_R,P^{\mathrm{pre}})$.
--
--   Write $\mathrm{Rep}(S)=\{i\in N : A_i\cap S\neq\emptyset\}$ for the voters represented by $S$ and $\mathrm{rep}(S)=|\mathrm{Rep}(S)|/n$ for the fraction of represented voters (Definition 16). Then
--   $$\mathrm{Rep}(P_0)\subseteq \mathrm{Rep}(P^{\mathrm{pre}})\subseteq \mathrm{Rep}(P^{\mathrm{post}})\subseteq \mathrm{Rep}(P^*),$$
--   and consequently
--   $$\mathrm{rep}(P_0)\le \mathrm{rep}(P^{\mathrm{pre}})\le \mathrm{rep}(P^{\mathrm{post}})\le \mathrm{rep}(P^*).$$
--
--   Thus representation can only grow along a mixed execution: every voter represented after some stage remains represented in the final outcome. In particular, guarantees of the form "after the first stage every voter is represented" transfer directly to the whole mixed rule.
--
--   **Formalization Note** Executions and stages are `IsMixedExecution` and `HasStage` from the platform definitions; $\mathrm{Rep}$ and $\mathrm{rep}$ are `representedVoters` and `representedFraction`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definitions 1-2 (voting rules, mixed voting rules) and Definition 16 (fraction of represented voters).

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem mixed_execution_representation_monotone {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
    (P₀ Pstar : Finset P) (R : VotingRule n P) (B : ℝ) (pre post : Finset P)
    (h : IsMixedExecution I rules budgets P₀ Pstar)
    (hs : HasStage I rules budgets P₀ Pstar R B pre post) :
    representedVoters I P₀ ⊆ representedVoters I pre ∧
    representedVoters I pre ⊆ representedVoters I post ∧
    representedVoters I post ⊆ representedVoters I Pstar ∧
    representedFraction I P₀ ≤ representedFraction I pre ∧
    representedFraction I pre ≤ representedFraction I post ∧
    representedFraction I post ≤ representedFraction I Pstar := by sorry

end MixedPB
