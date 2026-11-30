-- Prove2me | Theorems.hex_8a.hex_bb.Thm_FoundationsML_ModelSelection_balanced_subgradients_of_phi_loss_minimizer
-- name    : FoundationsML.ModelSelection.balanced_subgradients_of_phi_loss_minimizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:51:13.944756+00:00
-- url     : https://prove2.me/theorems/8abbb9d5-8add-440d-b860-5627d3b06385
-- title:
--   A minimizer of $L_\Phi(x,\cdot)$ has balanced subgradients $\eta v_1=(1-\eta)v_2$ (Eq. 4.11)
-- statement:
--   A minimizer of the pointwise $\Phi$-loss has balanced subgradients (Eq. (4.11)).
--
--   Let $\Phi:\mathbb R\to\mathbb R$ be convex and let $\eta\in[0,1]$ (the value $\eta(x)$ of the conditional label probability at a point $x$). Consider the pointwise $\Phi$-loss
--   $$L_\Phi(x,w)=\eta\,\Phi(-w)+(1-\eta)\,\Phi(w),\qquad w\in\mathbb R.$$
--   If $u\in\mathbb R$ minimizes $L_\Phi(x,\cdot)$, then there exist a subgradient $v_1\in\partial\Phi(-u)$ and a subgradient $v_2\in\partial\Phi(u)$, that is, $\Phi(w)\ge\Phi(-u)+v_1(w+u)$ and $\Phi(w)\ge\Phi(u)+v_2(w-u)$ for all $w$, such that
--   $$\eta\,v_1=(1-\eta)\,v_2.$$
--
--   In the proof of Proposition 4.6, a point $u^*$ minimizes $u\mapsto L_\Phi(x,u)$ iff $0\in\partial L_\Phi(x,u^*)=-\eta\,\partial\Phi(-u^*)+(1-\eta)\,\partial\Phi(u^*)$, which is the balance condition (4.11). This theorem is the necessity direction of that characterization; together with `phi_loss_minimizer_of_balanced_subgradients` it gives the full equivalence used to compare the signs of $h^*_\Phi(x)$ and $h^*(x)$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, proof of Proposition 4.6, p. 76, Eq. (4.11) ("u* is a minimizer of u -> L_Phi(x,u) iff the subdifferential of that function at u* contains 0 ...")

import Mathlib

namespace FoundationsML.ModelSelection

/-- Necessity of the optimality condition (4.11) (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, proof of Proposition 4.6, p. 76): for convex
`Φ : ℝ → ℝ` and `η ∈ [0,1]`, if `u` minimizes `w ↦ L_Φ(x,w) = η Φ(−w) + (1 − η) Φ(w)`, then
there exist subgradients `v₁ ∈ ∂Φ(−u)` and `v₂ ∈ ∂Φ(u)` with `η v₁ = (1 − η) v₂`. -/
theorem balanced_subgradients_of_phi_loss_minimizer (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ) (η u : ℝ)
    (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hmin : ∀ w, η * Φ (-u) + (1 - η) * Φ u ≤ η * Φ (-w) + (1 - η) * Φ w) :
    ∃ v₁ v₂ : ℝ, (∀ w, Φ (-u) + v₁ * (w - (-u)) ≤ Φ w) ∧ (∀ w, Φ u + v₂ * (w - u) ≤ Φ w) ∧
      η * v₁ = (1 - η) * v₂ := by sorry

end FoundationsML.ModelSelection
