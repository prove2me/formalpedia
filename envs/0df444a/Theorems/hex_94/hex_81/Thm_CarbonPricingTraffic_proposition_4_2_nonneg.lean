-- Prove2me | Theorems.hex_94.hex_81.Thm_CarbonPricingTraffic_proposition_4_2_nonneg
-- name    : CarbonPricingTraffic.proposition_4_2_nonneg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:52:42.274251+00:00
-- url     : https://prove2.me/theorems/948167fe-54c4-5abc-963d-7881c736b181
-- title:
--   Proposition 4.2 (proof): the potential $\langle g(x),x\rangle/(\kappa+1)$ is nonnegative
-- statement:
--   Let $g:\mathbb R^P\to\mathbb R^P$ be positively homogeneous of degree $\kappa\ge0$, i.e. $g(\alpha x)=\alpha^\kappa g(x)$ for $\alpha>0$, and let
--   $$
--   \Psi(x)=\frac{1}{\kappa+1}\langle g(x),x\rangle\qquad\text{(eq. (8))}.
--   $$
--   Assume $\Psi$ satisfies the first-order convexity inequality $\Psi(y)\ge\Psi(x)+\langle g(x),y-x\rangle$ for all $x,y\in\mathbb R^P_{\ge0}$. If $\kappa=0$, assume moreover that $g\ge0$ on $\mathbb R^P_{\ge0}$. Then:
--
--   1. if $\kappa>0$, then $g(0)=0$;
--   2. $\Psi(x)\ge0$ for every $x\in\mathbb R^P_{\ge0}$.
--
--   This is the last step of the converse direction of Proposition 4.2: "For $\kappa>0$, nonnegativity of $\Psi$ follows from convexity of $\Psi$ together with $\Psi(0)=0$ and $g(0)=0$ (due to homogeneity); for $\kappa=0$ it follows directly from the assumed nonnegativity of $g$."
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Proposition 4.2 (converse direction), p. 22

import Mathlib

namespace CarbonPricingTraffic

/-- **Nonnegativity of the potential in the proof of Proposition 4.2** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 22). Let
`g : ℝ^P → ℝ^P` be positively homogeneous of degree `κ ≥ 0` and let `Ψ(x) = ⟨g(x), x⟩ / (κ + 1)`
(eq. (8)) satisfy the first-order convexity inequality `Ψ(y) ≥ Ψ(x) + ⟨g(x), y - x⟩` on the
orthant `ℝ^P_{≥0}`. If `κ = 0`, assume moreover that `g` is nonnegative on the orthant. Then
1. if `κ > 0`, then `g(0) = 0` ("due to homogeneity");
2. `Ψ(x) ≥ 0` for every `x ∈ ℝ^P_{≥0}`. -/
theorem proposition_4_2_nonneg {P : Type} [Fintype P] (g : (P → ℝ) → (P → ℝ)) (κ : ℝ)
    (hκ : 0 ≤ κ) (hhom : ∀ α : ℝ, 0 < α → ∀ x, g (α • x) = α ^ κ • g x)
    (hfo : ∀ x y : P → ℝ, (∀ p, 0 ≤ x p) → (∀ p, 0 ≤ y p) →
      1 / (κ + 1) * (g x ⬝ᵥ x) + g x ⬝ᵥ (y - x) ≤ 1 / (κ + 1) * (g y ⬝ᵥ y))
    (hg0 : κ = 0 → ∀ x : P → ℝ, (∀ p, 0 ≤ x p) → ∀ p, 0 ≤ g x p) :
    (0 < κ → g 0 = 0) ∧ ∀ x : P → ℝ, (∀ p, 0 ≤ x p) → 0 ≤ 1 / (κ + 1) * (g x ⬝ᵥ x) := by sorry

end CarbonPricingTraffic
