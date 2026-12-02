-- Prove2me | Theorems.hex_5a.hex_ab.Thm_GMCPBandit_Regret_two_step_oracle_error
-- name    : GMCPBandit.Regret.two_step_oracle_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:03:25.256867+00:00
-- url     : https://prove2.me/theorems/5aab8b81-cb46-5b51-a71a-529897ddd91f
-- title:
--   2sWL oracle bound: error $\le4\gamma/c$ when $\beta_{\min}\ge(5/c+a)\lambda$
-- statement:
--   Let $\mathcal L(\beta')=\frac1n\sum_{j=1}^nf(r_j\mid x_j^\top\beta')$ be the empirical loss of $n\ge1$ samples with rewards in $[-R_{\max},R_{\max}]$, and let $\widehat\beta_{\rm 2sWL}$ be the output of the 2-step weighted Lasso with parameters $\lambda>0$ and $a$, computed with a selection rule that minimizes the weighted-Lasso objective (3) over the ball $\|\beta'\|_1\le b$. Let $\beta^*$ be feasible ($\|\beta^*\|_1\le b$) and supported on $S$, and let $G$ be a vector such that:
--
--   1. **(subgradient)** $G^\top(\beta'-\beta^*)\le\mathcal L(\beta')-\mathcal L(\beta^*)$ for all feasible $\beta'$;
--   2. **(curvature)** for every feasible $\beta'$ with $u=\beta'-\beta^*$ in the cone $\|u_{S^c}\|_1\le3\|u_S\|_1$,
--   $$c\,\|u_S\|_1^2\le\mathcal L(\beta')-\mathcal L(\beta^*)-G^\top u,$$
--   with $c>0$ and $ca\ge15$;
--   3. **(small score)** $|G_j|\le\gamma\le\lambda/4$ for every coordinate $j$, with $\gamma\ge0$;
--   4. **(beta-min)** $|\beta^*_j|\ge\big(\tfrac5c+a\big)\lambda$ for every $j\in S$.
--
--   Then
--   $$\big\|\widehat\beta_{\rm 2sWL}-\beta^*\big\|_1\ \le\ \frac{4\gamma}{c}.$$
--
--   Without condition 4, `two_step_wl_error` gives the bound $5\lambda/c$, which carries the bias of the penalty. Under condition 4, the first-step Lasso estimate is within $5\lambda/c$ of $\beta^*$, so every coordinate in $S$ exceeds $a\lambda$ and the MCP weight $P'_{a,\lambda}$ vanishes there, while the weights off $S$ stay above $\lambda(1-5/(ca))\ge\tfrac23\lambda$. The second step is then an unpenalized fit on $S$, as for the oracle estimator, and its error is controlled by the score $\gamma$ alone. With $\gamma$ of order $n^{-1/2}$ this is the rate $\|\widehat\beta-\beta^*\|_1=O(n^{-1/2})$ without logarithmic factor that underlies Proposition 1 and Proposition 6, and hence the $\log T$ regret of Theorem 1.
--
--   **Formalization Note** Typically $G=\nabla\mathcal L(\beta^*)$. The proof applies `weighted_lasso_cone_error` twice: with all weights $\lambda$ for the first step, and with weights $0$ on $S$ and at least $\lambda-5\lambda/(ca)$ off $S$ for the second step.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 12, Proposition 1 (beta_min ≥ 96s/κ + aλ: 2sWL recovers the oracle estimator) and §4.1 (MCP weights vanish on large coordinates, p. 11); p. ec5, proof of Proposition 6 (condition beta_min ≥ (96ns/(κ|A|) + a)λ)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Oracle property of the 2sWL estimate, deterministic form** (Proposition 1, p. 12, and the
condition `β_min ≥ (96ns/(κ|𝒜|) + a)λ` in the proof of Proposition 6). Under the hypotheses of
`two_step_wl_error` (curvature `c` on the cone, `ca ≥ 15`, `|∇ℒ(β)| ≤ λ/4`), if moreover
`|∇ℒ(β)_j| ≤ γ ≤ λ/4` for all `j` and every nonzero coordinate of the true `β` has
`|β_j| ≥ (5/c + a)λ`, then the second step puts zero weight on the support and
`‖β̂_2sWL − β‖₁ ≤ 4γ/c`: the error is of the order of the score, with no `λ` bias. -/
theorem two_step_oracle_error {d : ℕ} (g : ℝ → ℝ → ℝ) (Rmax b : ℝ) (sel : WLSelector d)
    (hsel : IsWLSelector g Rmax b sel) (n : ℕ) (hn : 1 ≤ n) (D : Fin n → (Fin d → ℝ) × ℝ)
    (hD : ∀ j, (D j).2 ∈ Set.Icc (-Rmax) Rmax) (S : Finset (Fin d)) (βs G : Fin d → ℝ)
    (hβs : l1 βs ≤ b) (hsupp : ∀ j, j ∉ S → βs j = 0) (lam a c : ℝ) (hlam : 0 < lam)
    (hc : 0 < c) (hca : 15 ≤ c * a)
    (hgrad : ∀ j, |G j| ≤ lam / 4) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ : ∀ j, |G j| ≤ γ)
    (hγlam : γ ≤ lam / 4) (hβmin : ∀ j ∈ S, 5 * lam / c + a * lam ≤ |βs j|)
    (hconv : ∀ β' ∈ feasibleBall d b,
      G ⬝ᵥ (β' - βs) ≤ (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ β')) / n -
        (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ βs)) / n)
    (hcurv : ∀ β' ∈ feasibleBall d b,
      l1 (restrictTo Sᶜ (β' - βs)) ≤ 3 * l1 (restrictTo S (β' - βs)) →
      c * l1 (restrictTo S (β' - βs)) ^ 2 ≤ (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ β')) / n -
        (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ βs)) / n - G ⬝ᵥ (β' - βs)) :
    l1 (twoStepEst sel lam a n D - βs) ≤ 4 * γ / c := by sorry

end GMCPBandit.Regret
