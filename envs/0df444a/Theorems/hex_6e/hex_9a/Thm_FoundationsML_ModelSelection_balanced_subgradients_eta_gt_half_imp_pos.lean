-- Prove2me | Theorems.hex_6e.hex_9a.Thm_FoundationsML_ModelSelection_balanced_subgradients_eta_gt_half_imp_pos
-- name    : FoundationsML.ModelSelection.balanced_subgradients_eta_gt_half_imp_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:48:00.348212+00:00
-- url     : https://prove2.me/theorems/6e9af811-ac02-494b-8ce5-023d8cc9432d
-- title:
--   $\eta>\tfrac12$, $\eta v_1=(1-\eta)v_2$ with $v_1\in\partial\Phi(-u),v_2\in\partial\Phi(u)$ $\Rightarrow$ $u>0$ (Prop. 4.6)
-- statement:
--   If $\eta>\frac12$, a point with balanced subgradients is positive (converse sign argument in the proof of Proposition 4.6).
--
--   Let $\Phi:\mathbb R\to\mathbb R$ be convex and differentiable at $0$ with $\Phi'(0)>0$, and let $\frac12<\eta\le1$. Let $u\in\mathbb R$, let $v_1$ be a subgradient of $\Phi$ at $-u$ and $v_2$ a subgradient of $\Phi$ at $u$, with the balance condition (4.11)
--   $$\eta\,v_1=(1-\eta)\,v_2.$$
--   Then
--   $$u>0.$$
--
--   This is the book's argument for "$h^*(x)>0\Rightarrow u^*>0$" in Proposition 4.6. If $u<0$, then $u<-u$, so $v_2\le v_1$ by monotonicity of subgradients. Also $\Phi'(0)\le v_1$, so $v_1>0$, and then $(1-\eta)v_2\le(1-\eta)v_1<\eta v_1$, contradicting (4.11). If $u=0$, both subgradients equal $\Phi'(0)$, forcing $\eta=\frac12$. Together with `balanced_subgradients_of_phi_loss_minimizer`, this shows that every minimizer $h^*_\Phi(x)$ of $L_\Phi(x,\cdot)$ is positive when $h^*(x)>0$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, proof of Proposition 4.6, p. 76 ('Conversely, if h*(x) > 0 then eta(x) > 1 - eta(x) ... Thus, we must have -u* <= u*, that is u* >= 0, and more specifically u* > 0')

import Mathlib

namespace FoundationsML.ModelSelection

/-- The converse sign argument in the proof of Proposition 4.6 (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, p. 76): for convex `Φ` with
`Φ'(0) > 0` and `1/2 < η ≤ 1`, if `v₁ ∈ ∂Φ(−u)`, `v₂ ∈ ∂Φ(u)` and `η v₁ = (1 − η) v₂`, then
`u > 0`, i.e. `h*(x) > 0` forces `h*_Φ(x) > 0`. -/
theorem balanced_subgradients_eta_gt_half_imp_pos (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ) (d : ℝ) (hd : HasDerivAt Φ d 0)
    (hd0 : 0 < d) (η u v₁ v₂ : ℝ) (hη : 1 / 2 < η) (hη1 : η ≤ 1)
    (hv₁ : ∀ w, Φ (-u) + v₁ * (w - (-u)) ≤ Φ w) (hv₂ : ∀ w, Φ u + v₂ * (w - u) ≤ Φ w)
    (hbal : η * v₁ = (1 - η) * v₂) :
    0 < u := by sorry

end FoundationsML.ModelSelection
