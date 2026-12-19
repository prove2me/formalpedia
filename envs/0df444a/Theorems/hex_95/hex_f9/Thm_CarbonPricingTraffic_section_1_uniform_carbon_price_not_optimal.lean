-- Prove2me | Theorems.hex_95.hex_f9.Thm_CarbonPricingTraffic_section_1_uniform_carbon_price_not_optimal
-- name    : CarbonPricingTraffic.section_1_uniform_carbon_price_not_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:51:49.906728+00:00
-- url     : https://prove2.me/theorems/95f90b80-38ac-5736-b3d5-9747597beafa
-- title:
--   A single carbon price cannot implement the social optimum (three roads)
-- statement:
--   The paper's model prices only the externality: a single per-unit price $\lambda$ on emissions, as opposed to road tolls that can be set edge by edge. Edge tolls can implement any system optimum. This theorem shows that a uniform carbon price, in general, cannot implement the **social** optimum, whatever the social cost of carbon.
--
--   One commodity with demand $4$ chooses among three parallel roads:
--
--   1. road 1: travel time $z$, emission factor $0$;
--   2. road 2: travel time $z+1$, emission factor $1$;
--   3. road 3: travel time $z$, emission factor $2$.
--
--   For a social cost of carbon $\sigma$, the social cost of a flow is $S_\sigma(x)=T(x)+\sigma G(x)$, where $T(x)=\sum_p\tau_p(x)x_p$ is the total travel time and $G(x)=\sum_pg_px_p$ the total emission. For every $\sigma\in[0,3)$:
--
--   1. the social optimum $x^\sigma=\bigl(\tfrac{3+\sigma}{2},\,1,\,\tfrac{3-\sigma}{2}\bigr)$ minimizes $S_\sigma$ over all feasible flows;
--   2. for **every** carbon price $\lambda\in\mathbb R$, every Wardrop equilibrium $x\in\mathrm{WE}(\lambda)$ satisfies $S_\sigma(x)>S_\sigma(x^\sigma)$.
--
--   A single price shifts the three priced costs along one direction $(0,1,2)$, but implementing the optimum requires correcting all three roads independently. This illustrates the inherent inefficiency of pricing only the externality, which the paper quantifies through implementability factors and price-of-anarchy-type bounds.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, pp. 2-4 (pricing a per-unit externality rather than individual edges); Section 1.2, p. 8 (edge-based road pricing implements the system optimum)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **A single carbon price cannot implement the social optimum** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, pp. 2–4: unlike road
tolls, which can be set per edge, the model allows only "a per-unit price of the corresponding
induced externality"; Section 1.2, p. 8, contrasting edge-based tolls). One commodity with demand
`4` chooses among three parallel roads with travel times `z`, `z + 1` and `z` and emission factors
`0`, `1` and `2`. For every social cost of carbon `σ ∈ [0, 3)` the social cost
`S_σ(x) = T(x) + σ G(x)` has a minimizer over the feasible flows, but for every uniform carbon price
`λ` every Wardrop equilibrium at `λ` has strictly larger social cost than that minimizer. -/
theorem section_1_uniform_carbon_price_not_optimal :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 4, d_pos := fun _ => by norm_num }
    let τ : N.Flow → N.Flow := fun x ip => x ip + if (ip.2 : Fin 3) = 1 then 1 else 0
    let g0 : N.Path → ℝ := fun ip => ((ip.2 : Fin 3) : ℕ)
    let S : ℝ → N.Flow → ℝ := fun σ x => ∑ ip, τ x ip * x ip + σ * N.G1 g0 x
    ∀ σ : ℝ, 0 ≤ σ → σ < 3 →
      ∃ xs ∈ N.feasible, (∀ y ∈ N.feasible, S σ xs ≤ S σ y) ∧
        ∀ l : ℝ, ∀ x ∈ N.WE1 τ g0 l, S σ xs < S σ x := by sorry

end CarbonPricingTraffic
