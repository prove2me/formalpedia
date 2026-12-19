-- Prove2me | Theorems.hex_d8.hex_c0.Thm_MixedPB_budget_increase_variants_anonymous_neutral_currency_free
-- name    : MixedPB.budget_increase_variants_anonymous_neutral_currency_free
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:36:52.273739+00:00
-- url     : https://prove2.me/theorems/d8c0ff27-808d-55d7-82a1-43a8607651bb
-- title:
--   Budget-increase variants are anonymous, neutral and currency-free
-- statement:
--   Appendix D studies three ways to run MES with an increased budget after the pre-allocation. In each, the budget is raised by $x$ steps of size $\beta$, which turns the available share $\alpha$ into
--   $$
--   \alpha_x=\alpha+\frac{x\beta}{B}.
--   $$
--   1. **Ex-ante.** $(\pi,b)$ is a pre-allocation profile (payments $\pi$ for $P_0$, then rebalancing) for share $\alpha_x$.
--   2. **Intermediate.** $\pi$ is a feasible payment profile for $P_0$, and $b$ rebalances share $\alpha_x$ on top of $\pi$.
--   3. **Ex-post.** $(\pi,b)$ is a pre-allocation profile for share $\alpha$, and the final budgets are $b^x_i=b_i+x\beta/n$.
--
--   All three variants are compatible with the three standard symmetries.
--
--   1. **Anonymity.** Let $\tau$ be a permutation of the voters with $A'_i=A_{\tau(i)}$, the same costs and the same budget. Then $(\pi\circ\tau,b\circ\tau)$ is an ex-ante (respectively intermediate) profile for $I'$ if and only if $(\pi,b)$ is one for $I$. Likewise, $(\pi\circ\tau,b\circ\tau,b^x\circ\tau)$ is an ex-post profile for $I'$ if and only if $(\pi,b,b^x)$ is one for $I$.
--   2. **Neutrality.** Let $\sigma$ be a bijection of the projects with $c'(\sigma(p))=c(p)$ and the same budget. Then each variant holds for $(I',\sigma(P_0))$ with the same voter vectors if and only if it holds for $(I,P_0)$.
--   3. **Change of currency.** Let $s>0$ with $c'=s\,c$ and $B(I')=s\,B(I)$, and scale the increase step to $s\beta$. Then each variant holds for $I'$ with all voter vectors multiplied by $s$ if and only if it holds for $I$.
--
--   Thus the budget-increase extension of $\mathrm{MES}^{\mathrm M}$ treats voters and projects symmetrically and does not depend on the monetary unit.
--
--   **Formalization Note** The variants are `IsExAnteIncrease`, `IsIntermediateIncrease` and `IsExPostIncrease`, with increased share `IncreasedShare I α β x = α + x β / B`. The proof reuses the previously proved anonymity and currency-invariance results for the pre-allocation step.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix D (MES with Budget Increase: ex-ante, intermediate and ex-post variants).

import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease

namespace MixedPB

theorem budget_increase_variants_anonymous_neutral_currency_free {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] :
    (∀ (I I' : Instance n P) (τ : Fin n ≃ Fin n),
      (∀ i, I'.approvals i = I.approvals (τ i)) → I'.cost = I.cost → I'.budget = I.budget →
      ∀ (P₀ : Finset P) (α β : ℝ) (x : ℕ) (π b : Fin n → ℝ),
        (IsExAnteIncrease I' P₀ α β x (fun i => π (τ i)) (fun i => b (τ i)) ↔
          IsExAnteIncrease I P₀ α β x π b) ∧
        (IsIntermediateIncrease I' P₀ α β x (fun i => π (τ i)) (fun i => b (τ i)) ↔
          IsIntermediateIncrease I P₀ α β x π b) ∧
        ∀ bx : Fin n → ℝ,
          (IsExPostIncrease I' P₀ α β x (fun i => π (τ i)) (fun i => b (τ i))
              (fun i => bx (τ i)) ↔ IsExPostIncrease I P₀ α β x π b bx)) ∧
    (∀ (I I' : Instance n P) (σ : P ≃ P),
      (∀ p, I'.cost (σ p) = I.cost p) → I'.budget = I.budget →
      ∀ (P₀ : Finset P) (α β : ℝ) (x : ℕ) (π b : Fin n → ℝ),
        (IsExAnteIncrease I' (P₀.map σ.toEmbedding) α β x π b ↔
          IsExAnteIncrease I P₀ α β x π b) ∧
        (IsIntermediateIncrease I' (P₀.map σ.toEmbedding) α β x π b ↔
          IsIntermediateIncrease I P₀ α β x π b) ∧
        ∀ bx : Fin n → ℝ,
          (IsExPostIncrease I' (P₀.map σ.toEmbedding) α β x π b bx ↔
            IsExPostIncrease I P₀ α β x π b bx)) ∧
    (∀ (I I' : Instance n P) (s : ℝ), 0 < s → I'.budget = s * I.budget →
      (∀ p, I'.cost p = s * I.cost p) →
      ∀ (P₀ : Finset P) (α β : ℝ) (x : ℕ) (π b : Fin n → ℝ),
        (IsExAnteIncrease I' P₀ α (s * β) x (fun i => s * π i) (fun i => s * b i) ↔
          IsExAnteIncrease I P₀ α β x π b) ∧
        (IsIntermediateIncrease I' P₀ α (s * β) x (fun i => s * π i) (fun i => s * b i) ↔
          IsIntermediateIncrease I P₀ α β x π b) ∧
        ∀ bx : Fin n → ℝ,
          (IsExPostIncrease I' P₀ α (s * β) x (fun i => s * π i) (fun i => s * b i)
              (fun i => s * bx i) ↔ IsExPostIncrease I P₀ α β x π b bx)) := by sorry

end MixedPB
