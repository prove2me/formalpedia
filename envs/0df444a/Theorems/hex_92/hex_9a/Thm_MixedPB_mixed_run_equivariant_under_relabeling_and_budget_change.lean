-- Prove2me | Theorems.hex_92.hex_9a.Thm_MixedPB_mixed_run_equivariant_under_relabeling_and_budget_change
-- name    : MixedPB.mixed_run_equivariant_under_relabeling_and_budget_change
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:26:45.163485+00:00
-- url     : https://prove2.me/theorems/929a6608-705f-5928-8cff-72b79a575f56
-- title:
--   Mixed rules inherit equivariance from their constituent rules
-- statement:
--   Let $\mathcal M=[R_1,\dots,R_m]$ be a mixed rule with rule budgets $[B_1,\dots,B_m]$ (Definition 4). Let $I,I'$ be two instances on the same voters and the same project set $P$, let $f:\mathbb R\to\mathbb R$ be a transformation of budgets, and let $\sigma:P\to P$ be a bijection. Suppose every constituent rule is **equivariant** with respect to $(f,\sigma)$: for every rule budget $B$ and every set $S\subseteq P$ of already selected projects,
--   $$
--   R_j(I',f(B),\sigma(S))=\sigma\bigl(R_j(I,B,S)\bigr)\qquad(j=1,\dots,m).
--   $$
--   Then for all $P_0,P^*\subseteq P$, the execution of $\mathcal M$ on $I$ with budgets $[B_1,\dots,B_m]$ leads from $P_0$ to $P^*$ if and only if its execution on $I'$ with budgets $[f(B_1),\dots,f(B_m)]$ leads from $\sigma(P_0)$ to $\sigma(P^*)$.
--
--   The mixed construction therefore inherits every symmetry that its constituent rules share. Taking $\sigma$ to be a relabeling of the projects and $f=\mathrm{id}$ shows that a mixed rule built from neutral rules is neutral. Taking $\sigma=\mathrm{id}$ and $f(B)=sB$ shows that a mixed rule built from currency-free rules is currency-free.
--
--   **Formalization Note** Rules are deterministic functions `VotingRule n P = Instance n P → ℝ → Finset P → Finset P`. The relabeling acts on sets by `Finset.map σ.toEmbedding`, and `MixedRun` is the inductive execution relation of a mixed rule.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 3, Definition 4 (mixed voting rule) and Example 1.

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

namespace MixedPB

theorem mixed_run_equivariant_under_relabeling_and_budget_change {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (f : ℝ → ℝ) (σ : P ≃ P)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (hR : ∀ R ∈ rules, ∀ B S,
      R I' (f B) (S.map σ.toEmbedding) = (R I B S).map σ.toEmbedding)
    (P₀ Pstar : Finset P) :
    MixedRun I' rules (budgets.map f) (P₀.map σ.toEmbedding) (Pstar.map σ.toEmbedding) ↔
      MixedRun I rules budgets P₀ Pstar := by sorry

end MixedPB
