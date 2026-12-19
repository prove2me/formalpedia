-- Prove2me | Theorems.hex_88.hex_22.Thm_CarbonPricingTraffic_lemma_4_1_multi_emission_jacobian_nsd
-- name    : CarbonPricingTraffic.lemma_4_1_multi_emission_jacobian_nsd
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:13:24.538247+00:00
-- url     : https://prove2.me/theorems/8822ec5d-d237-58f9-9620-424e1702eab4
-- title:
--   Several pollutants: the price Jacobian of equilibrium emissions is negative semidefinite
-- statement:
--   This is the infinitesimal form of the price monotonicity of emissions for several pollutants. The matrix of price derivatives of the equilibrium emissions is negative semidefinite, so in particular every own-price effect is nonpositive.
--
--   Let $F$ be the set of feasible flows and let $\tau$ have a convex potential $\Phi$ (Definition 4.1). Let $J$ be a finite set of pollutants with constant emission rates $g_{j,p}$, write $G_j(x) = \sum_p g_{j,p} x_p$, and let $\mathrm{WE}(\lambda)$ be the Wardrop equilibria of $c^\lambda_p = \tau_p + \sum_j \lambda_j g_{j,p}$. Let $\lambda \mapsto x(\lambda)$ be any selection with $x(\lambda) \in \mathrm{WE}(\lambda)$ for all $\lambda \ge 0$, and consider the emission map
--   $$
--   E(\mu) = \bigl(G_j(x(\mu))\bigr)_{j \in J} \in \mathbb{R}^J .
--   $$
--   Let $\lambda \in \mathbb{R}^J$ have all coordinates positive, and suppose $E$ is differentiable at $\lambda$ with derivative $M$, so $M_{jk} = \partial E_j / \partial \lambda_k(\lambda)$. Then:
--
--   1. $M$ is negative semidefinite:
--   $$
--   \sum_{j \in J} h_j\, (M h)_j \le 0 \qquad \text{for every } h \in \mathbb{R}^J .
--   $$
--   2. Every own-price derivative is nonpositive:
--   $$
--   \frac{\partial G_j(x(\cdot))}{\partial \lambda_j}(\lambda) \le 0 \qquad \text{for every } j \in J .
--   $$
--
--   Lemma 4.1 of the source shows that for one pollutant a larger price never yields larger emissions, and Remark 4.1 extends this to scaling a fixed weighted price vector. This theorem gives the local form for an arbitrary price vector. Cross-price derivatives can have either sign, as the cross-effect examples show, but the matrix as a whole is negative semidefinite. Together with [lemma_4_1_multi_value_function](p2m:theorem/5ec3d9c9-eaaf-53f4-9218-d329eeccd472), where $E$ is the gradient of the concave value function, this is the statement that the Hessian of a concave function is negative semidefinite.
--
--   **Formalization Note.** The selection $x(\cdot)$ is an arbitrary function with $x(\mu) \in \mathrm{WE}(\mu)$ for $\mu \ge 0$. Differentiability is a Fréchet derivative `M` of $E$ at $\lambda$, and positivity of $\lambda$ keeps nearby price vectors in $\mathbb{R}^J_{\ge 0}$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Lemma 4.1 and Remark 4.1 (p. 25), price monotonicity of the externality; infinitesimal form for a price vector of several pollutants.

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Several pollutants: the price derivative of equilibrium emissions is negative semidefinite**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2:
Lemma 4.1 and Remark 4.1, p. 25, the monotonicity of the externality in the price; here its
infinitesimal form for a price vector). Let `τ` have a convex potential `Φ` on `F`, let the
externalities be constant, `g_{j,p}`, and let `x(·)` select an equilibrium `x(λ) ∈ WE(λ)` for every
`λ ≥ 0`. Let `λ` have all coordinates positive, and suppose `μ ↦ G(x(μ)) ∈ ℝ^J` is differentiable at
`λ` with derivative `M` (the matrix `∂G_j/∂λ_k`). Then:
1. `⟨h, M h⟩ ≤ 0` for every direction `h ∈ ℝ^J`.
2. In particular every own-price derivative is nonpositive: `∂G_j/∂λ_j = (M e_j)_j ≤ 0`. -/
theorem lemma_4_1_multi_emission_jacobian_nsd (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : J → N.Path → ℝ) (xf : (J → ℝ) → N.Flow)
    (hxf : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xf l ∈ N.WE τ (Inst.constExt g0) l)
    (l : J → ℝ) (hl : ∀ j, 0 < l j) (M : (J → ℝ) →L[ℝ] (J → ℝ))
    (hM : HasFDerivAt (fun μ j => Inst.totalExt (Inst.constExt g0) j (xf μ)) M l) :
    (∀ h : J → ℝ, ∑ j, h j * M h j ≤ 0) ∧ ∀ j, M (Pi.single j 1) j ≤ 0 := by sorry

end CarbonPricingTraffic
