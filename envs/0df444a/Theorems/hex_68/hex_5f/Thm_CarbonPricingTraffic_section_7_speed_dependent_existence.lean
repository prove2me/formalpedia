-- Prove2me | Theorems.hex_68.hex_5f.Thm_CarbonPricingTraffic_section_7_speed_dependent_existence
-- name    : CarbonPricingTraffic.section_7_speed_dependent_existence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:10:03.878801+00:00
-- url     : https://prove2.me/theorems/685f70e0-301d-5406-b7cd-1ad82a857884
-- title:
--   Wardrop equilibria exist under speed-dependent emission functions
-- statement:
--   Section 7 of the paper proposes calibrating the model with speed-dependent emission functions. Emission models such as COPERT give the emission per kilometre of a pollutant as a function of the travel speed. This theorem shows that carbon pricing with such emission functions always admits an equilibrium.
--
--   Consider a non-atomic routing game with commodities $i$, demands $d_i>0$ and paths $p$. Assume:
--
--   1. the travel-time functions $\tau_p(x)$ are continuous and positive on the set $F$ of feasible flows;
--   2. every path has a positive length $\ell_p>0$;
--   3. for each pollutant $j$ in a finite set $J$, the emission rate per unit distance $e_j(v)$ is a continuous function of the speed $v>0$.
--
--   The speed on path $p$ is $v_p(x)=\ell_p/\tau_p(x)$. The emission of pollutant $j$ caused by one unit of flow on path $p$ is
--
--   $$
--   g_{p,j}(x)=\ell_p\,e_j\!\left(\frac{\ell_p}{\tau_p(x)}\right).
--   $$
--
--   For every price vector $\lambda\in\mathbb R^J$, there is a feasible flow $x$ that is a Wardrop equilibrium for the priced costs
--
--   $$
--   c^\lambda_p(x)=\tau_p(x)+\sum_{j\in J}\lambda_j\,g_{p,j}(x).
--   $$
--
--   Moreover, $x$ solves the variational inequality $\sum_p c^\lambda_p(x)\,x_p\le\sum_p c^\lambda_p(x)\,y_p$ for every feasible flow $y$.
--
--   So the implementability framework of the paper does not need the distance proxy to have equilibria: for speed-dependent emissions there is an equilibrium at every price.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: calibrating the model with speed-dependent emission functions; Section 3.1, p. 10: existence of Wardrop equilibria for continuous costs

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Equilibria exist under speed-dependent emission functions** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40,
calibration with speed-dependent emission functions; existence of Wardrop equilibria for
continuous costs, Section 3.1, p. 10). Let the travel times `τ` be continuous and positive on the
feasible flows, let every path have positive length `ℓ_p`, and let every pollutant `j` have an
emission rate per unit distance `e_j(v)` that is a continuous function of the speed `v > 0`.
With the speed-dependent emissions `g_{p,j}(x) = ℓ_p · e_j(ℓ_p / τ_p(x))`, every price vector
admits a Wardrop equilibrium, which moreover solves the variational inequality of the priced
costs. -/
theorem section_7_speed_dependent_existence (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible)
    (hpos : ∀ x ∈ N.feasible, ∀ ip, 0 < τ x ip) (ℓ : N.Path → ℝ) (hℓ : ∀ ip, 0 < ℓ ip)
    (e : J → ℝ → ℝ) (he : ∀ j, ContinuousOn (e j) (Set.Ioi 0)) (price : J → ℝ) :
    let g : J → N.Flow → N.Flow := fun j x ip => ℓ ip * e j (ℓ ip / τ x ip)
    ∃ x ∈ N.WE τ g price, ∀ y ∈ N.feasible,
      ∑ ip, Inst.pricedCost τ g price x ip * x ip ≤ ∑ ip, Inst.pricedCost τ g price x ip * y ip := by sorry

end CarbonPricingTraffic
