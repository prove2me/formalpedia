-- Prove2me | Theorems.hex_c3.hex_e7.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_strict_implementability
-- name    : CarbonPricingTraffic.corollary_4_3_polynomial_strict_implementability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:55:58.3503+00:00
-- url     : https://prove2.me/theorems/c3e769f8-4795-5f66-b517-92121c6234d7
-- title:
--   Polynomial externalities: large prices strictly implement the budget $(d+1)B$
-- statement:
--   Consider a traffic network with a single externality class whose travel times $\tau$ have a convex potential $\Phi$. Let the externality be separable and polynomial in the edge loads $\ell_e(x)=\sum_{(i,p)}\delta_{e,(i,p)}x_{i,p}$ ($\delta\ge0$), with degrees $K\subseteq[0,d]$, $d\ge0$, and coefficients $a_{\kappa,e}\ge0$:
--   $$
--   g_{i,p}(x)=\sum_{\kappa\in K}\sum_e\delta_{e,(i,p)}\,a_{\kappa,e}\,\ell_e(x)^\kappa .
--   $$
--   Let $B\ge0$ be a budget and $y\in F$ a feasible flow with $G(y)<B$. Then:
--
--   1. there is a threshold $\lambda_0\ge0$ such that for every price $\lambda\ge\lambda_0$, the set $\mathrm{WE}(\lambda)$ is nonempty and every $x\in\mathrm{WE}(\lambda)$ satisfies
--   $$
--   G(x)\le(d+1)\,B;
--   $$
--   2. in particular the relaxed budget $(d+1)B$ is strictly implementable.
--
--   Corollary 4.3, statement 2, guarantees for this relaxed budget $B''=(d+1)B$ an implementing price and one respecting equilibrium via a constrained convex program. For a single class, every equilibrium respects it, at every sufficiently large price.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 4.3 statement 2 and its proof (pp. 23-24), single externality class

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Polynomial edge externalities: every sufficiently large price strictly implements `(d + 1) B`**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Corollary 4.3 statement 2, pp. 23–24, for a single externality class). Let `τ` have a convex potential
`Φ`, and let the externality be separable and polynomial in the edge loads
`ℓ_e(x) = ∑_{(i,p)} δ_{e,(i,p)} x_{i,p}` (`δ ≥ 0`), with degrees `K ⊆ [0, d]`, `d ≥ 0`, and coefficients
`a_{κ,e} ≥ 0`. If `B ≥ 0` and some feasible `y` has `G(y) < B`, then there is `λ₀ ≥ 0` such that for
every `λ ≥ λ₀`, `WE(λ)` is nonempty and all its flows satisfy `G(x) ≤ (d + 1) B`; in particular
`(d + 1) B` is strictly implementable. -/
theorem corollary_4_3_polynomial_strict_implementability (N : Inst) (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) {E : Type} [Fintype E]
    (δ : E → N.Path → ℝ) (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e)
    (B : ℝ) (hB : 0 ≤ B) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : Inst.totalExt (fun (_ : Unit) => fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () y < B) :
    (∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t →
      (N.WE τ (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => t)).Nonempty ∧
        ∀ x ∈ N.WE τ (fun (_ : Unit) => fun x k =>
            ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => t),
          Inst.totalExt (fun (_ : Unit) => fun x k =>
            ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () x ≤ (d + 1) * B) ∧
      N.StrictlyImplementable τ (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => (d + 1) * B) := by sorry

end CarbonPricingTraffic
