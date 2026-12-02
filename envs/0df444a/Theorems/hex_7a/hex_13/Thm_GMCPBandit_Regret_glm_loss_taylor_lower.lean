-- Prove2me | Theorems.hex_7a.hex_13.Thm_GMCPBandit_Regret_glm_loss_taylor_lower
-- name    : GMCPBandit.Regret.glm_loss_taylor_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:56:28.806449+00:00
-- url     : https://prove2.me/theorems/7a135ba7-8b33-5048-a05e-a22ce62d2bb2
-- title:
--   (EC.96): a lower bound $m$ on the sample Hessian along the segment gives Bregman remainder $\ge m/2$
-- statement:
--   Let $f(r\mid\eta)=-\log g(r\mid\eta)$ be smooth in $\eta$ for every $r\in[-R_{\max},R_{\max}]$ (A.5), and let $(x_j,r_j)$, $j=1,\dots,n$, be samples with $r_j\in[-R_{\max},R_{\max}]$. Write $L(\beta)=\frac1n\sum_jf(r_j\mid x_j^\top\beta)$ and $\nabla L(\beta^*)_i=\frac1n\sum_jf'(r_j\mid x_j^\top\beta^*)x_{j,i}$. Let $\beta^*,u\in\mathbb R^d$ and $m\in\mathbb R$, and suppose that for every $\tau\in[0,1]$
--   $$u^\top\nabla^2L(\beta^*+\tau u)\,u=\frac1n\sum_{j=1}^nf''\big(r_j\mid x_j^\top(\beta^*+\tau u)\big)\,(x_j^\top u)^2\ \ge\ m .$$
--   Then
--   $$L(\beta^*+u)-L(\beta^*)-\nabla L(\beta^*)^\top u\ \ge\ \frac m2 .$$
--
--   This is the second-order Taylor expansion (EC.96) used in the proof of Lemma EC.7: a restricted eigenvalue lower bound on the sample Hessian along the segment from $\beta^*$ to the estimate becomes the quadratic lower bound on the Bregman remainder that drives the Lasso error bound. Only the segment matters, so the bound may be checked on the feasible ball.
--
--   **Formalization Note** $f'$ and $f''$ are `deriv` and `iteratedDeriv 2` of $\eta\mapsto f(r\mid\eta)$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. ec15, proof of Lemma EC.7, display (EC.96) (second-order Taylor expansion of L at β^true)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Second-order Taylor bound (EC.96)** (p. ec15). If `η ↦ f(r | η)` is smooth for every
`r ∈ [−R_max, R_max]`, the rewards lie in that interval, and the Hessian quadratic form
`uᵀ∇²L(β* + τu)u = (1/n)∑ⱼ f''(rⱼ | xⱼᵀ(β* + τu))(xⱼᵀu)²` is at least `m` for every `τ ∈ [0, 1]`, then
`L(β* + u) − L(β*) − ∇L(β*)ᵀu ≥ m/2`. -/
theorem glm_loss_taylor_lower {d n : ℕ} (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η => negLogDens g r η))
    (D : Fin n → (Fin d → ℝ) × ℝ) (hD : ∀ j, (D j).2 ∈ Set.Icc (-Rmax) Rmax)
    (βs u : Fin d → ℝ) (m : ℝ)
    (hQ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, m ≤
      (∑ j, iteratedDeriv 2 (fun η => negLogDens g (D j).2 η) ((D j).1 ⬝ᵥ (βs + τ • u)) *
        ((D j).1 ⬝ᵥ u) ^ 2) / n) :
    m / 2 ≤ (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ (βs + u))) / n -
        (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ βs)) / n -
      (fun i => (∑ j, deriv (fun η => negLogDens g (D j).2 η) ((D j).1 ⬝ᵥ βs) * (D j).1 i) / n)
        ⬝ᵥ u := by sorry

end GMCPBandit.Regret
