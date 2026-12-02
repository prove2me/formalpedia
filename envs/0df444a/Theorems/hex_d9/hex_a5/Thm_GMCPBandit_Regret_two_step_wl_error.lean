-- Prove2me | Theorems.hex_d9.hex_a5.Thm_GMCPBandit_Regret_two_step_wl_error
-- name    : GMCPBandit.Regret.two_step_wl_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:49:56.604851+00:00
-- url     : https://prove2.me/theorems/d9a507eb-fe18-5969-94c0-b74fcd66567a
-- title:
--   2-step weighted Lasso: $\|\hat\beta_{2sWL}-\beta^*\|_1\le5\lambda/c$ under the gradient and restricted-curvature events
-- statement:
--   Let $(x_j,r_j)$, $j=1,\dots,n$ ($n\ge1$), be samples with $r_j\in[-R_{\max},R_{\max}]$, let $L(\beta)=\frac1n\sum_{j=1}^nf(r_j\mid x_j^\top\beta)$ be the negative log-likelihood, and let $\beta^W(w)$ be any weighted Lasso estimate of (3), i.e. a minimizer of $L(\beta)+\sum_iw_i|\beta_i|$ over the feasible ball $B_b=\{\|\beta\|_1\le b\}$. The 2-step weighted Lasso with inputs $\lambda>0$ and $a$ computes $\beta_1=\beta^W(\lambda,\dots,\lambda)$, then the weights $w_j=P'_{\lambda,a}(|\beta_{1,j}|)=\max(0,\lambda-|\beta_{1,j}|/a)$ if $\beta_{1,j}\ne0$ and $w_j=\lambda$ otherwise, and returns $\hat\beta=\beta^W(w)$.
--
--   Let $\beta^*\in B_b$ vanish outside $S$, and let $c>0$ with $ca\ge15$. Suppose there is $G\in\mathbb R^d$ such that, for every $\beta\in B_b$ with $u=\beta-\beta^*$,
--   1. $G^\top u\le L(\beta)-L(\beta^*)$, and $\|G\|_\infty\le\lambda/4$;
--   2. if $\|u_{S^c}\|_1\le3\|u_S\|_1$, then $L(\beta)-L(\beta^*)-G^\top u\ge c\|u_S\|_1^2$.
--
--   Then
--   $$\|\hat\beta-\beta^*\|_1\le\frac{5\lambda}{c}.$$
--
--   In the paper, $G=\nabla L(\beta^{\mathrm{true}})$, condition 1 is the gradient event of Lemma EC.7 and condition 2 follows from the restricted eigenvalue condition on the sample Hessian. The lemma shows that the MCP re-weighting of the second step never increases the $\ell_1$ error beyond the order $\lambda/c$, which is the ingredient behind Proposition 4.
--
--   **Formalization Note** The selection rule is any rule satisfying `IsWLSelector`, and the estimate is `twoStepEst sel λ a n D`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 12 (2sWL procedure), p. 11 Eq. (3); analysis as in pp. ec14–ec15 (Lemma EC.7) and ec18–ec19 (Lemma EC.9)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **2-step weighted Lasso, deterministic error bound** (2sWL, p. 12). For a weighted-Lasso
selection rule over `B_b`, `n ≥ 1` samples with rewards in `[−R_max, R_max]`, `β* ∈ B_b` supported in
`S`, `λ > 0`, `c > 0`, `ca ≥ 15`: if `G` is a subgradient of the empirical loss
`L(β) = (1/n)∑ⱼ f(rⱼ | xⱼᵀβ)` at `β*` on `B_b` with `‖G‖_∞ ≤ λ/4`, and the Bregman remainder of `L`
is at least `c‖u_S‖₁²` on the cone, then the 2sWL estimate satisfies `‖β̂ − β*‖₁ ≤ 5λ/c`. -/
theorem two_step_wl_error {d : ℕ} (g : ℝ → ℝ → ℝ) (Rmax b : ℝ) (sel : WLSelector d)
    (hsel : IsWLSelector g Rmax b sel) (n : ℕ) (hn : 1 ≤ n) (D : Fin n → (Fin d → ℝ) × ℝ)
    (hD : ∀ j, (D j).2 ∈ Set.Icc (-Rmax) Rmax) (S : Finset (Fin d)) (βs G : Fin d → ℝ)
    (hβs : l1 βs ≤ b) (hsupp : ∀ j, j ∉ S → βs j = 0) (lam a c : ℝ) (hlam : 0 < lam)
    (hc : 0 < c) (hca : 15 ≤ c * a)
    (hgrad : ∀ j, |G j| ≤ lam / 4)
    (hconv : ∀ β' ∈ feasibleBall d b,
      G ⬝ᵥ (β' - βs) ≤ (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ β')) / n -
        (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ βs)) / n)
    (hcurv : ∀ β' ∈ feasibleBall d b,
      l1 (restrictTo Sᶜ (β' - βs)) ≤ 3 * l1 (restrictTo S (β' - βs)) →
      c * l1 (restrictTo S (β' - βs)) ^ 2 ≤ (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ β')) / n -
        (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ βs)) / n - G ⬝ᵥ (β' - βs)) :
    l1 (twoStepEst sel lam a n D - βs) ≤ 5 * lam / c := by sorry

end GMCPBandit.Regret
