-- Prove2me | Theorems.hex_d4.hex_a1.Thm_MixedPB_equal_split_and_mes_style_symmetries
-- name    : MixedPB.equal_split_and_mes_style_symmetries
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:30:27.29272+00:00
-- url     : https://prove2.me/theorems/d4a1a3fa-e09d-56b6-b1d9-4abd2e163877
-- title:
--   Equal-Split and MES-Style payments are anonymous, neutral and currency-free
-- statement:
--   This result covers the first stage of the pre-allocation methods MES-Style (Method 2) and Equal-Split (Method 3): the voter payments $\pi$ for a pre-selected set $P_0$. Under each of the three standard symmetries, these payments transform in the expected way.
--
--   The **Equal-Split payment** of voter $i$ is
--   $$
--   \pi^{\mathrm{ES}}_i(I,P_0)=\sum_{p\in P_0\cap A_i}\frac{c(p)}{|N_p|}.
--   $$
--   The **MES-Style payments** $\pi$ are those that arise as follows. Start from budgets $B_{\mathrm{MES}}/n$. Process the projects of $P_0$ one at a time, in any order. For each project, its supporters pay MES-style equal shares (at rate $\rho$) if they can fund it together, and otherwise they spend their whole remaining budgets.
--
--   1. **Anonymity.** Let $\tau$ be a permutation of the voters with $A'_i=A_{\tau(i)}$ and $c'=c$. Then
--   $$
--   \pi^{\mathrm{ES}}_i(I',P_0)=\pi^{\mathrm{ES}}_{\tau(i)}(I,P_0)
--   $$
--   for all $P_0$ and $i$. Moreover, if $\pi$ is an MES-Style payment profile for $(I,B_{\mathrm{MES}},P_0)$, then $(\pi_{\tau(i)})_i$ is one for $(I',B_{\mathrm{MES}},P_0)$.
--   2. **Neutrality.** Let $\sigma$ be a bijection of the projects with $A'_i=\sigma(A_i)$ and $c'(\sigma(p))=c(p)$. Then
--   $$
--   \pi^{\mathrm{ES}}_i(I',\sigma(P_0))=\pi^{\mathrm{ES}}_i(I,P_0).
--   $$
--   Moreover, if $\pi$ is an MES-Style payment profile for $(I,B_{\mathrm{MES}},P_0)$, then $\pi$ is one for $(I',B_{\mathrm{MES}},\sigma(P_0))$.
--   3. **Change of currency.** Let $s>0$, $A'_i=A_i$ and $c'(p)=s\,c(p)$. Then
--   $$
--   \pi^{\mathrm{ES}}_i(I',P_0)=s\,\pi^{\mathrm{ES}}_i(I,P_0).
--   $$
--   Moreover, if $\pi$ is an MES-Style payment profile for $(I,B_{\mathrm{MES}},P_0)$, then $s\pi$ is one for $(I',sB_{\mathrm{MES}},P_0)$.
--
--   Together with the corresponding results for the Value-Based payments and the rebalancing step, this shows that every pre-allocation method of the paper is anonymous, neutral and currency-free.
--
--   **Formalization Note** The Equal-Split payments are `equalSplitPayment`. MES-Style payment profiles are `IsMESStylePayment`: a run `MESStyleRun` from `mesStyleStart B_MES` that has processed exactly `P₀`, with `paid = π`. Each MES-Style statement holds for every processing order and every tie-breaking.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 4, Method 2 (MES-Style) and Method 3 (Equal-Split).

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle

namespace MixedPB

theorem equal_split_and_mes_style_symmetries {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] :
    (∀ (I I' : Instance n P) (τ : Fin n ≃ Fin n),
      (∀ i, I'.approvals i = I.approvals (τ i)) → I'.cost = I.cost →
      (∀ P₀ i, equalSplitPayment I' P₀ i = equalSplitPayment I P₀ (τ i)) ∧
      ∀ (B : ℝ) (P₀ : Finset P) (π : Fin n → ℝ),
        IsMESStylePayment I B P₀ π → IsMESStylePayment I' B P₀ (fun i => π (τ i))) ∧
    (∀ (I I' : Instance n P) (σ : P ≃ P),
      (∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding) →
      (∀ p, I'.cost (σ p) = I.cost p) →
      (∀ P₀ i, equalSplitPayment I' (P₀.map σ.toEmbedding) i = equalSplitPayment I P₀ i) ∧
      ∀ (B : ℝ) (P₀ : Finset P) (π : Fin n → ℝ),
        IsMESStylePayment I B P₀ π → IsMESStylePayment I' B (P₀.map σ.toEmbedding) π) ∧
    (∀ (I I' : Instance n P) (s : ℝ), 0 < s → I'.approvals = I.approvals →
      (∀ p, I'.cost p = s * I.cost p) →
      (∀ P₀ i, equalSplitPayment I' P₀ i = s * equalSplitPayment I P₀ i) ∧
      ∀ (B : ℝ) (P₀ : Finset P) (π : Fin n → ℝ),
        IsMESStylePayment I B P₀ π → IsMESStylePayment I' (s * B) P₀ (fun i => s * π i)) := by sorry

end MixedPB
