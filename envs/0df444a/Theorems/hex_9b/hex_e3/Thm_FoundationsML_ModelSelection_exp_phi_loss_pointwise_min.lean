-- Prove2me | Theorems.hex_9b.hex_e3.Thm_FoundationsML_ModelSelection_exp_phi_loss_pointwise_min
-- name    : FoundationsML.ModelSelection.exp_phi_loss_pointwise_min
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:26:48.965801+00:00
-- url     : https://prove2.me/theorems/9be36ce0-ed95-5893-9859-643f829f3acd
-- title:
--   Exponential loss: $\min_u\eta e^{-u}+(1-\eta)e^u=2\sqrt{\eta(1-\eta)}$ at $u=\frac12\log\frac\eta{1-\eta}$
-- statement:
--   The minimal pointwise exponential loss (Section 4.7).
--
--   Let $\Phi(u)=e^u$ be the exponential loss and $\eta\in(0,1)$ (the value $\eta(x)$ at a point $x$). Then:
--
--   1. for every $u\in\mathbb R$, $$L_\Phi(x,u)=\eta e^{-u}+(1-\eta)e^{u}\ \ge\ 2\sqrt{\eta(1-\eta)};$$
--   2. equality holds at $$u^*=h^*_\Phi(x)=\tfrac12\log\frac{\eta}{1-\eta}.$$
--
--   The $\Phi$-Bayes solution $\frac12\log\frac{\eta}{1-\eta}$ has the sign of $h^*(x)=\eta-\frac12$, as Proposition 4.6 predicts, and $L_\Phi(x,h^*_\Phi(x))=2\sqrt{\eta(1-\eta)}$. This is the computation behind the book's claim that the exponential loss satisfies the assumption of Theorem 4.7 with $s=2$ and $c=\frac1{\sqrt2}$, since $L_\Phi(x,0)-L_\Phi(x,h^*_\Phi(x))=1-2\sqrt{\eta(1-\eta)}$ (see `exp_loss_surrogate_condition`).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, definition of h*_Phi (p. 75) and the exponential-loss example after Theorem 4.7 (p. 77)

import Mathlib

namespace FoundationsML.ModelSelection

/-- The Φ-Bayes solution of the exponential loss (Mohri, Rostamizadeh & Talwalkar, *Foundations
of Machine Learning*, 2nd ed., 2018, Section 4.7, p. 77): for `Φ(u) = e^u` and `η ∈ (0,1)`,
`min_u L_Φ(x,u) = min_u η e^{−u} + (1 − η) e^{u} = 2 √(η(1 − η))`, attained at
`u = ½ log(η/(1 − η))`. -/
theorem exp_phi_loss_pointwise_min (η : ℝ) (h0 : 0 < η) (h1 : η < 1) :
    (∀ u : ℝ, 2 * Real.sqrt (η * (1 - η)) ≤ η * Real.exp (-u) + (1 - η) * Real.exp u) ∧
      η * Real.exp (-(Real.log (η / (1 - η)) / 2)) +
          (1 - η) * Real.exp (Real.log (η / (1 - η)) / 2) = 2 * Real.sqrt (η * (1 - η)) := by sorry

end FoundationsML.ModelSelection
