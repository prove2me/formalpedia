-- Prove2me | Theorems.hex_b8.hex_6b.Thm_MixedPB_mes_neutral
-- name    : MixedPB.mes_neutral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:09:29.731966+00:00
-- url     : https://prove2.me/theorems/b86b370e-3e08-56ed-a801-07cbb8c2edb8
-- title:
--   MES is neutral
-- statement:
--   Let $I$ and $I'$ be participatory budgeting instances on the same voters and projects, related by a relabeling of the projects. That is, there is a bijection $\sigma:P\to P$ such that every ballot is relabeled, $A'_i=\sigma(A_i)$, and every cost moves with its project, $c'(\sigma(p))=c(p)$. Let $\mu,\mu'$ be satisfaction functions with $\mu'(\sigma(p))=\mu(p)$, let $P_0$ be a pre-selected set and $(b_i)$ initial voter budgets.
--
--   If $T$ is an outcome of MES on $I$ with satisfaction $\mu$, started from $P_0$ with budgets $(b_i)$, then $\sigma(T)$ is an outcome of MES on $I'$ with satisfaction $\mu'$, started from $\sigma(P_0)$ with the same budgets $(b_i)$. This holds for every tie-breaking.
--
--   So MES is **neutral**: it treats projects only through their supporters, costs and satisfaction values, never through their names. Applying the statement to $\sigma^{-1}$ gives the converse.
--
--   **Formalization Note** The relabeling is `σ : P ≃ P` with `I'.approvals i = (I.approvals i).map σ.toEmbedding`, `I'.cost (σ p) = I.cost p` and `μ' (σ p) = μ p`; outcomes are `IsMESOutcome`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Method of Equal Shares) and Section 7.2 (MES for general satisfaction functions).

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem mes_neutral {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (σ : P ≃ P)
    (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
    (hcost : ∀ p, I'.cost (σ p) = I.cost p) (μ μ' : P → ℝ) (hμ : ∀ p, μ' (σ p) = μ p)
    (P₀ : Finset P) (b : Fin n → ℝ) (T : Finset P) (h : IsMESOutcome I μ P₀ b T) :
    IsMESOutcome I' μ' (P₀.map σ.toEmbedding) b (T.map σ.toEmbedding) := by sorry

end MixedPB
