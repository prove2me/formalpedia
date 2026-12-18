-- Prove2me | Theorems.hex_da.hex_38.Thm_CarbonPricingTraffic_proposition_4_2_potential
-- name    : CarbonPricingTraffic.proposition_4_2_potential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:52:41.724809+00:00
-- url     : https://prove2.me/theorems/da38ad35-1869-5eb9-97a5-b7c0a2bb6876
-- title:
--   Proposition 4.2 (proof): $\Psi(x)=\langle g(x),x\rangle/(\kappa+1)$ is a potential of $g$
-- statement:
--   Let $g:\mathbb R^P\to\mathbb R^P$ be differentiable with Jacobian $Jg(x)$. Assume the Jacobian is symmetric, $\langle Jg(x)u,v\rangle=\langle Jg(x)v,u\rangle$ for all $u,v$, and that $g$ is positively homogeneous of degree $\kappa\ge0$:
--   $$
--   g(\alpha x)=\alpha^{\kappa}g(x)\qquad(\alpha>0).
--   $$
--   Then:
--
--   1. (Euler's theorem, componentwise) $Jg(x)\,x=\kappa\,g(x)$ for every $x$;
--   2. the function
--   $$
--   \Psi(x):=\frac{1}{\kappa+1}\,\langle g(x),x\rangle\qquad\text{(eq. (8))}
--   $$
--   is a potential of $g$: for all $x,v$, the derivative of $t\mapsto\Psi(x+tv)$ at $t=0$ equals $\langle g(x),v\rangle$. In other words, $\nabla\Psi=g$.
--
--   This is the computation $\nabla\Psi(x)=\frac{1}{\kappa+1}\bigl((Jg(x))^\top x+g(x)\bigr)=\frac{1}{\kappa+1}(\kappa g(x)+g(x))=g(x)$ in the converse direction of Proposition 4.2. It produces a homogeneous potential of degree $\kappa+1$ for every homogeneous externality with symmetric Jacobian.
--
--   **Formalization Note** The gradient identity is stated through directional derivatives along every direction $v$. Differentiability and homogeneity are assumed on all of $\mathbb R^P$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Proposition 4.2 (converse direction), eq. (8), p. 22

import Mathlib

namespace CarbonPricingTraffic

/-- **The converse direction in the proof of Proposition 4.2, eq. (8)** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 22). Let
`g : ℝ^P → ℝ^P` be differentiable with symmetric Jacobian `Jg(x)` (`⟨Jg(x) u, v⟩ = ⟨Jg(x) v, u⟩`)
and positively homogeneous of degree `κ ≥ 0`: `g(α x) = α^κ g(x)` for `α > 0`. Then
1. (Euler, componentwise) `Jg(x) x = κ g(x)`;
2. `Ψ(x) := ⟨g(x), x⟩ / (κ + 1)` is a potential of `g`: for all `x, v`, the map
   `t ↦ Ψ(x + t v)` has derivative `⟨g(x), v⟩` at `t = 0`, i.e. `∇Ψ = g`. -/
theorem proposition_4_2_potential {P : Type} [Fintype P] (g : (P → ℝ) → (P → ℝ))
    (Jg : (P → ℝ) → ((P → ℝ) →L[ℝ] (P → ℝ))) (κ : ℝ) (hκ : 0 ≤ κ)
    (hJ : ∀ x, HasFDerivAt g (Jg x) x)
    (hsym : ∀ x u v, Jg x u ⬝ᵥ v = Jg x v ⬝ᵥ u)
    (hhom : ∀ α : ℝ, 0 < α → ∀ x, g (α • x) = α ^ κ • g x) :
    (∀ x, Jg x x = κ • g x) ∧
    ∀ x v, HasDerivAt (fun t : ℝ => 1 / (κ + 1) * (g (x + t • v) ⬝ᵥ (x + t • v))) (g x ⬝ᵥ v) 0 := by sorry

end CarbonPricingTraffic
