-- Prove2me | Theorems.hex_67.hex_8c.Thm_CarbonPricingTraffic_section_7_speed_dependent_vehicle_classes
-- name    : CarbonPricingTraffic.section_7_speed_dependent_vehicle_classes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:47:30.166306+00:00
-- url     : https://prove2.me/theorems/678ca0df-5464-5a87-92b7-85efb042d8c3
-- title:
--   Time-affine emissions by vehicle class act as class-specific distance prices $\lambda a_i/(1+\lambda c_i)$
-- statement:
--   This result extends the time-affine emission reduction to several vehicle classes. It addresses the speed-dependent emission functions suggested in the paper's conclusion, and it connects to commodity-specific (heterogeneous) prices from the related work.
--
--   Consider a network with commodities $i\in I$, which we read as vehicle classes, paths $p\in P_i$ and travel times $\tau_{i,p}(x)$. The emission per unit of flow on path $p$ of class $i$ is affine in its travel time with class-specific intensities:
--   $$g_{i,p}(x)=a_i\,\ell_{i,p}+c_i\,\tau_{i,p}(x),\qquad a_i,c_i\ge0 .$$
--   For example, electric vehicles have $a_i=c_i=0$, and heavy vehicles have large $a_i$. Let $\lambda\ge0$ be a uniform carbon price and define the **effective distance price** of class $i$:
--   $$\mu_i=\frac{\lambda a_i}{1+\lambda c_i}.$$
--
--   1. The Wardrop equilibria under the carbon price, $WE(\lambda)$, are exactly the Wardrop equilibria for the costs
--   $$\tau_{i,p}(x)+\mu_i\,\ell_{i,p}.$$
--   2. $\mu_i\ge0$ for every class $i$.
--   3. If $c_i>0$, then $\mu_i\le a_i/c_i$.
--
--   A uniform carbon price therefore acts on route choice as a set of differentiated, class-specific distance prices. A class whose emissions are purely time-proportional ($a_i=0$) routes exactly as without pricing, and for every class the effective price saturates below $a_i/c_i$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40 (speed-dependent emission functions); Section 1.2, p. 8 (heterogeneous prices); Definition 2.1, p. 9

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Time-affine emissions with vehicle classes: commodity-specific effective distance prices**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 7, p. 40: "speed-dependent emission functions"; heterogeneous
commodity-specific prices as in Section 1.2, p. 8). Let the emission of a path of commodity `i`
(a vehicle class) be affine in its travel time, `g_{i,p}(x) = a_i ℓ_{i,p} + c_i τ_{i,p}(x)` with
class-specific intensities `a_i, c_i ≥ 0`. Then for every price `λ ≥ 0`, `WE(λ)` equals the set of
Wardrop equilibria for the costs `τ_{i,p}(x) + μ_i ℓ_{i,p}` with the commodity-specific effective
prices `μ_i = λ a_i / (1 + λ c_i)`. In particular a class with `a_i = 0` routes as without pricing,
and a uniform carbon price acts as differentiated distance prices `μ_i ≤ a_i / c_i` (for `c_i > 0`). -/
theorem section_7_speed_dependent_vehicle_classes (N : Inst) (τ : N.Flow → N.Flow)
    (ℓ : N.Path → ℝ) (a c : N.I → ℝ) (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i) (lam : ℝ)
    (hlam : 0 ≤ lam) :
    let g : Unit → N.Flow → N.Flow := fun _ x ip => a ip.1 * ℓ ip + c ip.1 * τ x ip
    let μ : N.I → ℝ := fun i => lam * a i / (1 + lam * c i)
    N.WE τ g (fun _ => lam) = {x | N.IsWardrop (fun y ip => τ y ip + μ ip.1 * ℓ ip) x} ∧
    (∀ i, 0 ≤ μ i) ∧ (∀ i, 0 < c i → μ i ≤ a i / c i) := by sorry

end CarbonPricingTraffic
