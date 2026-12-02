-- Prove2me | Theorems.hex_8f.hex_92.Thm_GMCPBandit_Regret_glm_loss_subgradient
-- name    : GMCPBandit.Regret.glm_loss_subgradient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:56:28.662819+00:00
-- url     : https://prove2.me/theorems/8f92a84c-63ac-559c-93b3-6890b873ac9b
-- title:
--   (EC.89): the gradient of the GLM negative log-likelihood is a subgradient, $L(\beta')-L(\beta^*)\ge\nabla L(\beta^*)^\top(\beta'-\beta^*)$
-- statement:
--   Let $f(r\mid\eta)=-\log g(r\mid\eta)$ and suppose, as in A.5, that for every $r\in[-R_{\max},R_{\max}]$ the map $\eta\mapsto f(r\mid\eta)$ is smooth and convex. For samples $(x_j,r_j)$, $j=1,\dots,n$, with $r_j\in[-R_{\max},R_{\max}]$, let
--   $$L(\beta)=\frac1n\sum_{j=1}^nf(r_j\mid x_j^\top\beta),\qquad \nabla L(\beta^*)_i=\frac1n\sum_{j=1}^nf'(r_j\mid x_j^\top\beta^*)\,x_{j,i},$$
--   where $f'$ is the derivative in $\eta$. Then for all $\beta^*,\beta'\in\mathbb R^d$,
--   $$\nabla L(\beta^*)^\top(\beta'-\beta^*)\le L(\beta')-L(\beta^*).$$
--
--   This is the convexity step (EC.89) of the Lasso analysis: the gradient of the empirical loss at the true parameter is a subgradient, which is what the cone condition of the (weighted) Lasso needs.
--
--   **Formalization Note** The gradient is written out coordinatewise; `deriv` is the derivative in $\eta$. If $n=0$ both sides are $0$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. ec14, proof of Lemma EC.7, display (EC.89) (convexity of L under A.5)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **(EC.89)** (p. ec14). If `η ↦ f(r | η)` is smooth and convex for every `r ∈ [−R_max, R_max]`
(A.5), then for samples with rewards in `[−R_max, R_max]` the empirical negative log-likelihood
`L(β) = (1/n)∑ⱼ f(rⱼ | xⱼᵀβ)` satisfies `∇L(β*)ᵀ(β' − β*) ≤ L(β') − L(β*)` for all `β*, β'`, where
`∇L(β*)ᵢ = (1/n)∑ⱼ f'(rⱼ | xⱼᵀβ*) x_{j,i}`. -/
theorem glm_loss_subgradient {d n : ℕ} (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η => negLogDens g r η) ∧
      ConvexOn ℝ Set.univ (fun η => negLogDens g r η))
    (D : Fin n → (Fin d → ℝ) × ℝ) (hD : ∀ j, (D j).2 ∈ Set.Icc (-Rmax) Rmax)
    (βs β' : Fin d → ℝ) :
    (fun i => (∑ j, deriv (fun η => negLogDens g (D j).2 η) ((D j).1 ⬝ᵥ βs) * (D j).1 i) / n)
        ⬝ᵥ (β' - βs) ≤
      (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ β')) / n -
        (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ βs)) / n := by sorry

end GMCPBandit.Regret
