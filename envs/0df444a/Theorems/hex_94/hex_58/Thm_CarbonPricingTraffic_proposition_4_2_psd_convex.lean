-- Prove2me | Theorems.hex_94.hex_58.Thm_CarbonPricingTraffic_proposition_4_2_psd_convex
-- name    : CarbonPricingTraffic.proposition_4_2_psd_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:52:44.363053+00:00
-- url     : https://prove2.me/theorems/9458370e-421a-597c-9925-c9edf6ea37f7
-- title:
--   Proposition 4.2 (proof): a positive semidefinite Jacobian of $g=\nabla\Psi$ makes $\Psi$ convex
-- statement:
--   Let $\Psi:\mathbb R^P\to\mathbb R$ be differentiable with gradient $g$, i.e. $D\Psi(x)(v)=\langle g(x),v\rangle$. Let $g:\mathbb R^P\to\mathbb R^P$ be differentiable with Jacobian $Jg(x)$, and suppose the Jacobian is positive semidefinite:
--   $$
--   \langle Jg(x)\,v,v\rangle\ge0\qquad\text{for all }x,v\in\mathbb R^P .
--   $$
--   Then $\Psi$ is convex on $\mathbb R^P$.
--
--   This is the step "The fact that the Jacobian of $g(x)$ is positive semidefinite now implies that $\Psi$ is convex" in the converse direction of Proposition 4.2. There it is applied to the potential $\Psi(x)=\langle g(x),x\rangle/(\kappa+1)$ of eq. (8), whose Hessian is the Jacobian of $g$.
--
--   **Formalization Note** The statement is on all of $\mathbb R^P$. Symmetry of the Jacobian is not needed for this step.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Proposition 4.2 (converse direction), p. 22

import Mathlib

namespace CarbonPricingTraffic

/-- **Convexity from a positive semidefinite Jacobian, in the proof of Proposition 4.2**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, p. 22: "The fact that the Jacobian of `g(x)` is positive semidefinite now
implies that `Ψ` is convex"). Let `Ψ : ℝ^P → ℝ` be differentiable with gradient `g`
(`DΨ(x)(v) = ⟨g(x), v⟩`), and let `g` be differentiable with Jacobian `Jg(x)` that is positive
semidefinite: `⟨Jg(x) v, v⟩ ≥ 0` for all `x, v`. Then `Ψ` is convex on `ℝ^P`. -/
theorem proposition_4_2_psd_convex {P : Type} [Fintype P] (Ψ : (P → ℝ) → ℝ)
    (DΨ : (P → ℝ) → ((P → ℝ) →L[ℝ] ℝ)) (g : (P → ℝ) → (P → ℝ))
    (Jg : (P → ℝ) → ((P → ℝ) →L[ℝ] (P → ℝ)))
    (hΨ : ∀ x, HasFDerivAt Ψ (DΨ x) x) (hgrad : ∀ x v, DΨ x v = g x ⬝ᵥ v)
    (hg : ∀ x, HasFDerivAt g (Jg x) x) (hpsd : ∀ x v, 0 ≤ Jg x v ⬝ᵥ v) :
    ConvexOn ℝ Set.univ Ψ := by sorry

end CarbonPricingTraffic
