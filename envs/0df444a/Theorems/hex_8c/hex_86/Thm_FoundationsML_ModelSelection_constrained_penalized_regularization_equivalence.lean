-- Prove2me | Theorems.hex_8c.hex_86.Thm_FoundationsML_ModelSelection_constrained_penalized_regularization_equivalence
-- name    : FoundationsML.ModelSelection.constrained_penalized_regularization_equivalence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:11:18.335227+00:00
-- url     : https://prove2.me/theorems/8c86223a-97a4-4ae1-ac9b-72e5a29c86ec
-- title:
--   Constrained $\min_{R(h)\le\gamma}F(h)$ vs. regularized $\min_h F(h)+\lambda R(h)$: equivalence via a Lagrange multiplier
-- statement:
--   Equivalence of the constrained and the penalized (regularized) formulations of Section 4.6.
--
--   Section 4.6 states that the constrained problem $\operatorname{argmin}_{h\in H_\gamma}\widehat R_S(h)$, with $H_\gamma=\{h: R(h)\le\gamma\}$, "can be equivalently written as the unconstrained optimization problem $\operatorname{argmin}_{h\in H}\widehat R_S(h)+\lambda R(h)$, for some $\lambda>0$". This theorem makes both directions precise for an arbitrary objective $F$ (e.g. the empirical surrogate loss) and regularizer $R$.
--
--   1. **Penalized $\Rightarrow$ constrained.** Let $D$ be any set, $F,R:D\to\mathbb R$, and $\lambda\ge0$. If $h_\lambda\in D$ minimizes $F+\lambda R$ over $D$, then $$F(h_\lambda)\le F(g)\qquad\text{for all }g\in D\text{ with }R(g)\le R(h_\lambda),$$ that is, $h_\lambda$ solves the constrained problem with $\gamma=R(h_\lambda)$.
--   2. **Constrained $\Rightarrow$ penalized (Lagrange multiplier).** Let $D$ be a convex subset of a real vector space and $F,R$ convex on $D$, as for regularizers $R(h)=\|h\|^p$, $p\ge1$, and convex surrogate losses. Let $\gamma\in\mathbb R$ satisfy Slater's condition: $R(h_0)<\gamma$ for some $h_0\in D$. If $h^*\in D$ with $R(h^*)\le\gamma$ minimizes $F$ over $\{h\in D:R(h)\le\gamma\}$, then there is $\lambda\ge0$ with $$\lambda\,(R(h^*)-\gamma)=0\qquad\text{and}\qquad F(h^*)+\lambda R(h^*)\le F(h)+\lambda R(h)\quad\text{for all }h\in D.$$
--
--   Thus, in the convex setting of regularization-based algorithms, the solutions of the constrained SRM-type problem are exactly those obtained from the regularized objective with a suitable regularization parameter. The multiplier may be $0$ when the constraint is inactive, in which case the problem reduces to ERM, the $\lambda=0$ case mentioned in the book.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.6 Regularization-based algorithms, constrained vs. unconstrained formulation (p. 73)

import Mathlib

open Set

namespace FoundationsML.ModelSelection

/-- Constrained vs. penalized (regularized) model selection (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.6, p. 73): (1) a minimizer of
`F + λ R` with `λ ≥ 0` minimizes `F` over `{R ≤ R(h_λ)}`; (2) conversely, for convex `F`, `R`
on a convex set satisfying Slater's condition, every minimizer of `F` over `{R ≤ γ}` minimizes
`F + λ R` for some Lagrange multiplier `λ ≥ 0` with `λ (R(h*) − γ) = 0`. -/
theorem constrained_penalized_regularization_equivalence :
    (∀ {α : Type} (D : Set α) (F R : α → ℝ) (lam : ℝ), 0 ≤ lam → ∀ h ∈ D,
      (∀ g ∈ D, F h + lam * R h ≤ F g + lam * R g) →
      ∀ g ∈ D, R g ≤ R h → F h ≤ F g) ∧
    (∀ {E : Type} [AddCommGroup E] [Module ℝ E] (D : Set E) (F R : E → ℝ) (γ : ℝ),
      ConvexOn ℝ D F → ConvexOn ℝ D R → (∃ h₀ ∈ D, R h₀ < γ) →
      ∀ hs ∈ D, R hs ≤ γ → (∀ h ∈ D, R h ≤ γ → F hs ≤ F h) →
      ∃ lam : ℝ, 0 ≤ lam ∧ lam * (R hs - γ) = 0 ∧
        ∀ h ∈ D, F hs + lam * R hs ≤ F h + lam * R h) := by sorry

end FoundationsML.ModelSelection
