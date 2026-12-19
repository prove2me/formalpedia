-- Prove2me | Theorems.hex_aa.hex_02.Thm_MixedPB_value_based_payments_neutral
-- name    : MixedPB.value_based_payments_neutral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:14:57.845527+00:00
-- url     : https://prove2.me/theorems/aa02c771-cd07-5dfb-b15e-abb38c20be67
-- title:
--   Value-based pre-allocation is neutral
-- statement:
--   Let $I$ and $I'$ be participatory budgeting instances on the same voters and the same project set $P$, related by a relabeling of the projects. That is, there is a bijection $\sigma:P\to P$ with $A'_i=\sigma(A_i)$ for every voter $i$ and $c'(\sigma(p))=c(p)$ for every project $p$. Let $\mu,\mu'$ be satisfaction functions with $\mu'(\sigma(p))=\mu(p)$, let $B_{\mathrm{MES}}$ be the MES spending limit and $P_0\subseteq P$ the pre-selected set. Write $v_I(p)=|N_p|\,\mu(p)/c(p)$ for the value of a project. Then:
--
--   1. values move with their projects: $v_{I'}(\sigma(p))=v_I(p)$ for every $p$;
--   2. $v^*$ is the threshold value for $(I,\mu,B_{\mathrm{MES}},P_0)$ if and only if it is the threshold value for $(I',\mu',B_{\mathrm{MES}},\sigma(P_0))$;
--   3. the value-based payments agree voter by voter: for every $v^*$ and every voter $i$,
--   $$
--   \sum_{p\in\sigma(P_0)\cap A'_i}\frac{\mu'(p)}{\max\{v_{I'}(p),v^*\}}=\sum_{p\in P_0\cap A_i}\frac{\mu(p)}{\max\{v_I(p),v^*\}};
--   $$
--   4. consequently, $(\pi,v^*)$ is a value-based payment profile for $(I,\mu,B_{\mathrm{MES}},P_0)$ if and only if it is one for $(I',\mu',B_{\mathrm{MES}},\sigma(P_0))$.
--
--   So the value-based pre-allocation of the paper is **neutral**: renaming the projects (and carrying the pre-selection along) does not change what any voter is charged.
--
--   **Formalization Note** The relabeling is `σ : P ≃ P` with `I'.approvals i = (I.approvals i).map σ.toEmbedding`, `I'.cost (σ p) = I.cost p` and `μ' (σ p) = μ p`. The objects are `projectValue`, `IsThresholdValue`, `valueBasedPayment` and `IsValueBasedPayment`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.2 (value-based pre-allocation for general satisfaction functions).

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

namespace MixedPB

theorem value_based_payments_neutral {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (σ : P ≃ P)
    (happ : ∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding)
    (hcost : ∀ p, I'.cost (σ p) = I.cost p) (μ μ' : P → ℝ) (hμ : ∀ p, μ' (σ p) = μ p)
    (B_MES : ℝ) (P₀ : Finset P) :
    (∀ p, projectValue I' μ' (σ p) = projectValue I μ p) ∧
    (∀ v, IsThresholdValue I' μ' B_MES (P₀.map σ.toEmbedding) v ↔
      IsThresholdValue I μ B_MES P₀ v) ∧
    (∀ v i, valueBasedPayment I' μ' (P₀.map σ.toEmbedding) v i = valueBasedPayment I μ P₀ v i) ∧
    (∀ (π : Fin n → ℝ) (v : ℝ), IsValueBasedPayment I' μ' B_MES (P₀.map σ.toEmbedding) π v ↔
      IsValueBasedPayment I μ B_MES P₀ π v) := by sorry

end MixedPB
