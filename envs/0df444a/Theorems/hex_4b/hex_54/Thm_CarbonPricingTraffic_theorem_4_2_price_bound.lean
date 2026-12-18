-- Prove2me | Theorems.hex_4b.hex_54.Thm_CarbonPricingTraffic_theorem_4_2_price_bound
-- name    : CarbonPricingTraffic.theorem_4_2_price_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:28:31.797853+00:00
-- url     : https://prove2.me/theorems/4b541078-1ae7-5630-ab30-122cc5e761f7
-- title:
--   Price-wise bound $(1-\beta)G(x)\le\alpha G(y)+\langle\tau(y),y-x\rangle/t$ for smooth externalities
-- statement:
--   Consider a single externality class. Let the travel times $\tau$ have a convex potential $\Phi$, let the externality $g$ be $(\alpha,\beta)$-smooth, and let $y\in F$ be any feasible flow. Write $G(x)=\sum_{(i,p)}g_{i,p}(x)x_{i,p}$. Then:
--
--   1. For every price $t>0$ and every Wardrop equilibrium $x\in\mathrm{WE}(t)$,
--   $$
--   (1-\beta)\,G(x)\;\le\;\alpha\,G(y)+\frac{\langle\tau(y),\,y-x\rangle}{t}.
--   $$
--   2. For every $\varepsilon>0$ there is $t_0>0$ such that for all $t\ge t_0$ and all $x\in\mathrm{WE}(t)$,
--   $$
--   G(x)\;\le\;\frac{\alpha}{1-\beta}\,G(y)+\varepsilon .
--   $$
--
--   The inequality in item 1 is the central estimate of the proof of Theorem 4.2, stated here for an arbitrary price rather than the particular price chosen there. Item 2 says that as the price grows, equilibrium externalities eventually fall below $\frac{\alpha}{1-\beta}\min_{y\in F}G(y)+\varepsilon$, so $\frac{\alpha}{1-\beta}$ bounds the asymptotic inefficiency of pricing. Item 1 also gives an explicit rate $O(1/t)$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 4.2 (p. 24): variational inequality, monotonicity of tau and smoothness, for a single class and arbitrary price

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Price-wise externality bound from the proof of Theorem 4.2** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 4.2, p. 24, for a
single externality class and an arbitrary price). Let `τ` have a convex potential `Φ`, let `g` be
`(α, β)`-smooth, and let `y` be any feasible flow. Then:
1. for every price `t > 0` and every `x ∈ WE(t)`,
   `(1 − β) G(x) ≤ α G(y) + ⟨τ(y), y − x⟩ / t`;
2. for every `ε > 0` there is `t₀ > 0` such that every `x ∈ WE(t)` with `t ≥ t₀` satisfies
   `G(x) ≤ α/(1 − β) · G(y) + ε`. -/
theorem theorem_4_2_price_bound (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (α β : ℝ)
    (hsm : IsSmooth N g α β) (y : N.Flow) (hy : y ∈ N.feasible) :
    (∀ t : ℝ, 0 < t → ∀ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
      (1 - β) * Inst.totalExt (fun (_ : Unit) => g) () x ≤
        α * Inst.totalExt (fun (_ : Unit) => g) () y + (∑ ip, τ y ip * (y ip - x ip)) / t) ∧
    ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
        Inst.totalExt (fun (_ : Unit) => g) () x ≤
          α / (1 - β) * Inst.totalExt (fun (_ : Unit) => g) () y + ε := by sorry

end CarbonPricingTraffic
