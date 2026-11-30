-- Prove2me | Theorems.hex_54.hex_09.Thm_FoundationsML_ModelSelection_regularizer_of_minimizer_tends_to_inf_as_lambda_to_infinity
-- name    : FoundationsML.ModelSelection.regularizer_of_minimizer_tends_to_inf_as_lambda_to_infinity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:08:51.486777+00:00
-- url     : https://prove2.me/theorems/5409b01f-6ad9-587f-a075-a6a933749171
-- title:
--   Regularization with $\lambda\to\infty$: $R(h_\lambda)\to\inf_h R(h)$ for minimizers $h_\lambda$ of $F+\lambda R$
-- statement:
--   As the regularization parameter grows, regularized solutions have asymptotically minimal complexity (Section 4.6).
--
--   Let $H$ be a nonempty hypothesis set, $F:H\to\mathbb R$ an objective bounded below (e.g. the empirical error or an empirical surrogate loss), and $R:H\to\mathbb R$ a regularization term bounded below. If, for each $\lambda>0$, $h_\lambda\in H$ minimizes the regularized objective $F+\lambda R$ over $H$, then
--   $$\lim_{\lambda\to\infty}R(h_\lambda)=\inf_{h\in H}R(h).$$
--
--   This quantifies the remark of Section 4.6 that "larger values of $\lambda$ further penalize more complex hypotheses". In the limit the regularized algorithm selects hypotheses of minimal complexity $R$, the opposite extreme from the ERM behaviour at $\lambda\to0$ (`regularized_objective_tends_to_erm_as_lambda_to_zero`).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.6 Regularization-based algorithms, remark that larger lambda further penalizes more complex hypotheses (p. 73)

import Mathlib

open Filter Topology

namespace FoundationsML.ModelSelection

/-- Large regularization parameters force minimal complexity (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.6, p. 73): if `F` and `R` are bounded
below and `h_λ` minimizes `F + λ R` for each `λ > 0`, then `R(h_λ) → inf_h R h` as `λ → ∞`. -/
theorem regularizer_of_minimizer_tends_to_inf_as_lambda_to_infinity {α : Type} [Nonempty α] (F R : α → ℝ) (hF : BddBelow (Set.range F))
    (hR : BddBelow (Set.range R)) (hl : ℝ → α)
    (hmin : ∀ lam : ℝ, 0 < lam → ∀ g, F (hl lam) + lam * R (hl lam) ≤ F g + lam * R g) :
    Tendsto (fun lam : ℝ => R (hl lam)) atTop (𝓝 (⨅ h, R h)) := by sorry

end FoundationsML.ModelSelection
