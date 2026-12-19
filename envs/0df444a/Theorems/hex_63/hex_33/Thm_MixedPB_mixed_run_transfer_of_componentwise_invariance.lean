-- Prove2me | Theorems.hex_63.hex_33.Thm_MixedPB_mixed_run_transfer_of_componentwise_invariance
-- name    : MixedPB.mixed_run_transfer_of_componentwise_invariance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:00:44.067233+00:00
-- url     : https://prove2.me/theorems/633395ed-4f30-588a-877b-09d3361dc732
-- title:
--   Invariances of the constituent rules transfer to mixed rules
-- statement:
--   A mixed rule $\mathcal M=[R_1,\dots,R_k]$ with rule budgets $(B_1,\dots,B_k)$ (Definition 4) runs its constituent rules in sequence: $P^{(j)}=R_j(I,B_j,P^{(j-1)})$, starting from $P^{(0)}=P_0$.
--
--   Let $I$ and $I'$ be two instances and let $f:\mathbb R\to\mathbb R$ be a transformation of budgets such that **every constituent rule commutes with it**:
--   $$
--   R_j(I',f(B),S)=R_j(I,B,S)\qquad\text{for all } j,\ B,\ S .
--   $$
--   Then for all $P_0$ and $P^*$,
--   $$
--   \mathcal M \text{ on } I' \text{ with budgets } (f(B_1),\dots,f(B_k)) \text{ maps } P_0 \text{ to } P^* \iff \mathcal M \text{ on } I \text{ with budgets } (B_1,\dots,B_k) \text{ maps } P_0 \text{ to } P^* .
--   $$
--
--   This is a transfer principle: any invariance of the individual rules carries over to every mixed rule built from them. Examples are invariance under a change of currency (with $f(B)=sB$) and under relabeling voters (with $f=\mathrm{id}$).
--
--   **Formalization Note** Mixed executions are the run relation `MixedRun I rules budgets P₀ Pstar`; rules are functions `Instance n P → ℝ → Finset P → Finset P` as in the platform's `VotingRule`, and the transformed budget list is `budgets.map f`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 3, Definition 4 (mixed voting rule: sequential execution of constituent rules with rule budgets).

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

namespace MixedPB

theorem mixed_run_transfer_of_componentwise_invariance {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (f : ℝ → ℝ) (rules : List (VotingRule n P)) (budgets : List ℝ)
    (hR : ∀ R ∈ rules, ∀ B S, R I' (f B) S = R I B S) (P₀ Pstar : Finset P) :
    MixedRun I' rules (budgets.map f) P₀ Pstar ↔ MixedRun I rules budgets P₀ Pstar := by sorry

end MixedPB
