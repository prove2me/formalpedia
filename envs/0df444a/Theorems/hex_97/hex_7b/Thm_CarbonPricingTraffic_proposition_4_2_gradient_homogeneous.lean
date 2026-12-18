-- Prove2me | Theorems.hex_97.hex_7b.Thm_CarbonPricingTraffic_proposition_4_2_gradient_homogeneous
-- name    : CarbonPricingTraffic.proposition_4_2_gradient_homogeneous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:26:36.695132+00:00
-- url     : https://prove2.me/theorems/977b2353-9c83-5d6a-af10-c0b7858612c1
-- title:
--   Proposition 4.2 (proof): the gradient of a $(\kappa+1)$-homogeneous potential is $\kappa$-homogeneous
-- statement:
--   Let $\Psi:\mathbb R^P\to\mathbb R$ be differentiable, with derivative $D\Psi(x)$ and gradient $g(x)=\nabla\Psi(x)$, i.e. $g(x)_p=D\Psi(x)(e_p)$. Suppose $\Psi$ is positively homogeneous of degree $\kappa+1$:
--   $$
--   \Psi(\alpha x)=\alpha^{\kappa+1}\Psi(x)\qquad\text{for all }\alpha>0,\ x\in\mathbb R^P .
--   $$
--   Then $g$ is positively homogeneous of degree $\kappa$:
--   $$
--   g(\alpha x)=\alpha^{\kappa}g(x)\qquad\text{for all }\alpha>0,\ x\in\mathbb R^P .
--   $$
--
--   This is the step "Taking the gradient of $\Psi(\alpha\cdot x)=\alpha^{\kappa+1}\cdot\Psi(x)$ implies $g(\alpha\cdot x)\cdot\alpha=\alpha^{\kappa+1}\cdot g(x)$. Dividing by $\alpha$ shows that $g$ is positively homogeneous of degree $\kappa$" in the forward direction of Proposition 4.2.
--
--   **Formalization Note** Differentiability and homogeneity are assumed on all of $\mathbb R^P$, which avoids one-sided derivatives at the boundary of the orthant. The real power $\alpha^\kappa$ is `Real.rpow`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Proposition 4.2 (forward direction), p. 22

import Mathlib

namespace CarbonPricingTraffic

/-- **The forward direction in the proof of Proposition 4.2** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 22). Let `Ψ : ℝ^P → ℝ` be
differentiable with derivative `DΨ(x)` and gradient `g(x)_p = DΨ(x)(e_p)`, and positively
homogeneous of degree `κ + 1`: `Ψ(α x) = α^{κ+1} Ψ(x)` for all `α > 0`. Taking the gradient of this
identity gives `α g(α x) = α^{κ+1} g(x)`, i.e. `g` is positively homogeneous of degree `κ`:
`g(α x) = α^κ g(x)`. -/
theorem proposition_4_2_gradient_homogeneous {P : Type} [Fintype P] [DecidableEq P]
    (Ψ : (P → ℝ) → ℝ) (DΨ : (P → ℝ) → ((P → ℝ) →L[ℝ] ℝ)) (g : (P → ℝ) → (P → ℝ)) (κ : ℝ)
    (hD : ∀ x, HasFDerivAt Ψ (DΨ x) x) (hg : ∀ x p, g x p = DΨ x (Pi.single p 1))
    (hhom : ∀ α : ℝ, 0 < α → ∀ x, Ψ (α • x) = α ^ (κ + 1) * Ψ x) :
    ∀ α : ℝ, 0 < α → ∀ x, g (α • x) = α ^ κ • g x := by sorry

end CarbonPricingTraffic
