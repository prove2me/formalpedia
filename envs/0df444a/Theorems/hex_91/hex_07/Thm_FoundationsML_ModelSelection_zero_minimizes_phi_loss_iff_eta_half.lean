-- Prove2me | Theorems.hex_91.hex_07.Thm_FoundationsML_ModelSelection_zero_minimizes_phi_loss_iff_eta_half
-- name    : FoundationsML.ModelSelection.zero_minimizes_phi_loss_iff_eta_half
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:28:42.839148+00:00
-- url     : https://prove2.me/theorems/910704c1-293c-5bbb-b0e2-305f8c8be296
-- title:
--   $0$ minimizes $L_\Phi(x,\cdot)$ iff $\eta(x)=\tfrac12$ (proof of Prop. 4.6)
-- statement:
--   The $\Phi$-Bayes solution vanishes exactly when the Bayes scoring function vanishes (proof of Proposition 4.6).
--
--   Let $\Phi:\mathbb R\to\mathbb R$ be convex and differentiable at $0$ with $\Phi'(0)>0$, and let $\eta\in[0,1]$ (the value $\eta(x)$ at a point $x$). Then $u=0$ minimizes the pointwise $\Phi$-loss $L_\Phi(x,u)=\eta\,\Phi(-u)+(1-\eta)\,\Phi(u)$, i.e.
--   $$L_\Phi(x,0)\le L_\Phi(x,w)\quad\text{for all }w\in\mathbb R,$$
--   if and only if
--   $$\eta=\tfrac12,\qquad\text{equivalently}\qquad h^*(x)=\eta(x)-\tfrac12=0.$$
--
--   This is the step "$h^*(x)=0$ iff $h^*_\Phi(x)=0$ iff $\eta(x)=\frac12$" in the proof of Proposition 4.6. If $0$ is a minimizer, the optimality condition (4.11) holds with subgradients of $\Phi$ at $0$, which equal $\Phi'(0)>0$ by differentiability, forcing $\eta=1-\eta$. Conversely, for $\eta=\frac12$ convexity gives $L_\Phi(x,w)\ge\Phi(0)$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, proof of Proposition 4.6, p. 76 ('If u* = 0, by the differentiability of Phi at 0 we have v1 = v2 = Phi'(0) > 0 and thus eta(x) = 1/2 ... Thus, h*(x) = 0 iff h*_Phi(x) = 0 iff eta(x) = 1/2')

import Mathlib

namespace FoundationsML.ModelSelection

/-- A step in the proof of Proposition 4.6 (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, p. 76): for convex `Φ`, differentiable at `0` with
`Φ'(0) > 0`, and `η ∈ [0,1]`, the point `u = 0` minimizes `u ↦ η Φ(−u) + (1 − η) Φ(u)` if and
only if `η = 1/2`; i.e. `h*_Φ(x) = 0` iff `h*(x) = 0`. -/
theorem zero_minimizes_phi_loss_iff_eta_half (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ) (d : ℝ) (hd : HasDerivAt Φ d 0)
    (hd0 : 0 < d) (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    (∀ w, η * Φ (-0) + (1 - η) * Φ 0 ≤ η * Φ (-w) + (1 - η) * Φ w) ↔ η = 1 / 2 := by sorry

end FoundationsML.ModelSelection
