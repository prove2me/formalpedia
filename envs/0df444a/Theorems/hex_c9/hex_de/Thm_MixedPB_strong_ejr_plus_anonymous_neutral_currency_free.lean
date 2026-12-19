-- Prove2me | Theorems.hex_c9.hex_de.Thm_MixedPB_strong_ejr_plus_anonymous_neutral_currency_free
-- name    : MixedPB.strong_ejr_plus_anonymous_neutral_currency_free
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:33:21.103323+00:00
-- url     : https://prove2.me/theorems/c9dec825-e763-5f42-8a45-0f6bc982c281
-- title:
--   Strong EJR+ is anonymous, neutral and currency-free
-- statement:
--   Recall $\alpha$-budget **Strong EJR+ up to any project** for an additive satisfaction function $\mu>0$ (Definition 11). An outcome $P^*$ satisfies it on an instance $I$ if for every project $p\notin P^*$ and every group $N'$ of voters with $N'\cap N_p\neq\emptyset$ there is a voter $i\in N'$ with
--   $$
--   \sum_{q\in(P^*\cup\{p\})\cap A_i}\mu(q)\min\Bigl\{\frac{c(q)}{|N'\cap N_q|\,\mu(q)},\frac{c(p)}{|N'\cap N_p|\,\mu(p)}\Bigr\}>\frac{\alpha B}{n}.
--   $$
--   This axiom satisfies all three standard symmetries.
--
--   1. **Anonymity.** Let $\tau$ be a permutation of the voters with $A'_i=A_{\tau(i)}$, the same costs, the same satisfaction function $\mu$ and the same budget. If $P^*$ satisfies $\alpha$-budget Strong EJR+ on $I$, then it satisfies it on $I'$.
--   2. **Neutrality.** Let $\sigma$ be a bijection of the projects with $A'_i=\sigma(A_i)$, $c'(\sigma(p))=c(p)$, $\mu'(\sigma(p))=\mu(p)$ and the same budget. If $P^*$ satisfies $\alpha$-budget Strong EJR+ on $I$ with $\mu$, then $\sigma(P^*)$ satisfies it on $I'$ with $\mu'$.
--   3. **Change of currency.** Let $s>0$, with the same ballots and satisfaction function, $c'(p)=s\,c(p)$ and $B(I')=s\,B(I)$. Then $P^*$ satisfies $\alpha$-budget Strong EJR+ on $I'$ if and only if it does on $I$.
--
--   Strong EJR+ is the proportionality guarantee of Theorem 5 for $\mathrm{MES}^{\mathrm{Value\text{-}Based}}$. Together with the earlier result that it is invariant under rescaling the satisfaction function, this shows that the guarantee does not depend on how voters, projects, money or utility are labelled or measured.
--
--   **Formalization Note** The axiom is `StrongEJRPlus I G α Pstar` with `G : GeneralSatisfaction I` (a satisfaction function with `0 < μ p`). The satisfaction functions of the two instances are given separately and related by the hypotheses on `G'.μ`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.2, Definition 11 (Strong EJR+ up to any project for general satisfaction functions) and Theorem 5.

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

namespace MixedPB

theorem strong_ejr_plus_anonymous_neutral_currency_free {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (α : ℝ) :
    (∀ (I I' : Instance n P) (τ : Fin n ≃ Fin n) (G : GeneralSatisfaction I)
      (G' : GeneralSatisfaction I') (T : Finset P),
      (∀ i, I'.approvals i = I.approvals (τ i)) → I'.cost = I.cost → G'.μ = G.μ →
      I'.budget = I.budget → StrongEJRPlus I G α T → StrongEJRPlus I' G' α T) ∧
    (∀ (I I' : Instance n P) (σ : P ≃ P) (G : GeneralSatisfaction I)
      (G' : GeneralSatisfaction I') (T : Finset P),
      (∀ i, I'.approvals i = (I.approvals i).map σ.toEmbedding) →
      (∀ p, I'.cost (σ p) = I.cost p) → (∀ p, G'.μ (σ p) = G.μ p) →
      I'.budget = I.budget →
      StrongEJRPlus I G α T → StrongEJRPlus I' G' α (T.map σ.toEmbedding)) ∧
    (∀ (I I' : Instance n P) (s : ℝ) (G : GeneralSatisfaction I)
      (G' : GeneralSatisfaction I') (T : Finset P), 0 < s →
      I'.approvals = I.approvals → (∀ p, I'.cost p = s * I.cost p) → G'.μ = G.μ →
      I'.budget = s * I.budget → (StrongEJRPlus I' G' α T ↔ StrongEJRPlus I G α T)) := by sorry

end MixedPB
