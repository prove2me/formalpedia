-- Prove2me | Theorems.hex_cb.hex_56.Thm_CarbonPricingTraffic_lemma_4_1_heterogeneous_valuations
-- name    : CarbonPricingTraffic.lemma_4_1_heterogeneous_valuations
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:09:01.651173+00:00
-- url     : https://prove2.me/theorems/cb562d07-33f3-5c18-b409-ff1fb8b61320
-- title:
--   Heterogeneous valuations: priced externality falls while physical emissions rise
-- statement:
--   Two commodities, cars ($i=0$) and trucks ($i=1$), each of demand $1$, choose between a congested road (path $0$), whose travel time equals its total load $x_{0,0}+x_{1,0}$, and a bypass (path $1$) with travel time $1$. A unit of flow on the road emits $e_{0,0}=1$ (car) or $e_{1,0}=3$ (truck), and the bypass emits nothing. The commodities weigh money against time differently: their trade-off factors are $\alpha_0=1$ and $\alpha_1=\tfrac1{10}$, so a carbon price $\lambda$ adds $\lambda\,g_{i,p}$ with $g_{i,p}=\alpha_ie_{i,p}$ to the perceived cost. Write $G(x)=\sum g_{i,p}x_{i,p}$ for the **priced (weighted) externality** and $E(x)=\sum e_{i,p}x_{i,p}$ for the **physical emission**. Then:
--
--   1. at price $0$, the flow $x^1$ with all cars on the road and all trucks on the bypass is a Wardrop equilibrium, with $G(x^1)=1$ and $E(x^1)=1$;
--   2. at price $\tfrac12$, the flow $x^2$ with all cars on the bypass, $\tfrac{17}{20}$ of the trucks on the road and $\tfrac3{20}$ on the bypass is a Wardrop equilibrium, with
--   $$G(x^2)=\tfrac{51}{200}<G(x^1),\qquad E(x^2)=\tfrac{51}{20}>E(x^1).$$
--
--   The paper models heterogeneous populations, who trade off time and money differently, as commodities with scaled externality factors. Lemma 4.1 then guarantees that the **weighted** externality $G$ decreases as the price rises, and here it does. The physical emission, however, more than doubles. The price pushes the price-sensitive cars off the road, and the freed capacity is taken by the time-sensitive, high-emission trucks.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 4 (carbon pricing with heterogeneous populations evaluating time and money differently) and Lemma 4.1, p. 25; sharpness example

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Heterogeneous time–money trade-offs: weighted externality falls but physical emissions rise**
(sharpness example for the carbon-pricing application with heterogeneous populations, Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 4:
commodities "evaluate the trade-off between the time costs `τ_{i,p}(x)` and the monetary costs
`∑_j λ_j g_{i,p,j}(x)` differently", and Lemma 4.1, p. 25). Two commodities of demand `1` (cars `0`
and trucks `1`) choose between a congested road (path `0`, travel time = its total load) and a
bypass (path `1`, travel time `1`). Physical emissions per unit on the road are `1` for a car and
`3` for a truck, and `0` on the bypass; the time–money trade-offs are `α₀ = 1` and `α₁ = 1/10`, so the
priced factors are `g_{i,p} = α_i e_{i,p}`. At price `0`, cars on the road and trucks on the bypass
form an equilibrium `x₁` with physical emission `1`; at price `1/2`, cars on the bypass and `17/20`
of the trucks on the road form an equilibrium `x₂` with physical emission `51/20`, while the
priced externality drops from `1` to `51/200`. -/
theorem lemma_4_1_heterogeneous_valuations :
    let N : Inst := { I := Fin 2, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip =>
      if (ip.2 : Fin 2) = 0 then x ⟨(0 : Fin 2), (0 : Fin 2)⟩ + x ⟨(1 : Fin 2), (0 : Fin 2)⟩ else 1
    let e : N.Path → ℝ := fun ip =>
      if (ip.2 : Fin 2) = 0 then (if (ip.1 : Fin 2) = 0 then 1 else 3) else 0
    let α : Fin 2 → ℝ := fun i => if i = 0 then 1 else 1 / 10
    let g0 : N.Path → ℝ := fun ip => α ip.1 * e ip
    let x₁ : N.Flow := fun ip =>
      if (ip.1 : Fin 2) = 0 then (if (ip.2 : Fin 2) = 0 then 1 else 0)
      else (if (ip.2 : Fin 2) = 0 then 0 else 1)
    let x₂ : N.Flow := fun ip =>
      if (ip.1 : Fin 2) = 0 then (if (ip.2 : Fin 2) = 0 then 0 else 1)
      else (if (ip.2 : Fin 2) = 0 then 17 / 20 else 3 / 20)
    x₁ ∈ N.WE1 τ g0 0 ∧ x₂ ∈ N.WE1 τ g0 (1 / 2) ∧
      N.G1 g0 x₁ = 1 ∧ N.G1 g0 x₂ = 51 / 200 ∧ N.G1 e x₁ = 1 ∧ N.G1 e x₂ = 51 / 20 := by sorry

end CarbonPricingTraffic
