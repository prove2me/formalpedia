-- Prove2me | Theorems.hex_da.hex_0a.Thm_CarbonPricingTraffic_section_6_2_affine_carbon_poa_sharp
-- name    : CarbonPricingTraffic.section_6_2_affine_carbon_poa_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:17:40.767551+00:00
-- url     : https://prove2.me/theorems/da0af100-a0f5-544e-8e8d-3ff140f6b895
-- title:
--   The $4/3$ bound for carbon pricing at the social cost of carbon is attained
-- statement:
--   Fix a carbon price $\sigma>0$. A single commodity with demand $1$ chooses between two parallel roads:
--
--   1. a **clean but congestible** road with travel time $\sigma z$ at load $z$ and emission factor $0$;
--   2. an **uncongested polluting** road with travel time $0$ and emission factor $1$.
--
--   Let $S(x)=\sum_p\tau_p(x)x_p+\sigma G(x)$ be the carbon-inclusive social cost, with $G(x)=x_2$ the emission. Then:
--
--   1. Wardrop equilibria under the carbon price $\sigma$ exist. In every equilibrium $x$ all traffic takes the clean road, so $G(x)=0$ and $S(x)=\sigma$.
--   2. The even split $y=(\tfrac12,\tfrac12)$ is feasible with $S(y)=\tfrac34\sigma$, hence
--   $$S(x)=\tfrac43\,S(y).$$
--
--   So the factor $4/3$ for edge-affine networks with a carbon price at the social cost of carbon cannot be improved, for any value of that price. The inefficiency here is caused by the carbon price itself: priced at $\sigma$, the polluting road costs as much as the fully congested clean road. Every driver therefore switches to the clean road and overloads it, although sending half the traffic on the polluting road would be socially better.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 14 (Roughgarden-Tardos 4/3 bound for affine functions after Definition 3.1); carbon pricing model, Section 1, p. 4; Pigou example

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The bound `4/3` under carbon pricing is attained** (sharpness of the Roughgarden–Tardos bound
for affine functions recalled after Definition 3.1 of Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 14, in the carbon-pricing setting of
Section 1, p. 4). Fix a carbon price `σ > 0`. One commodity with demand `1` chooses between a clean
but congestible road (travel time `σ z` at load `z`, emission `0`) and an uncongested polluting
road (travel time `0`, emission `1`). Then
1. Wardrop equilibria under the carbon price `σ` exist; in every one of them all traffic takes the
   clean road, the emission is `0` and the carbon-inclusive social cost
   `S(x) = ⟨τ(x), x⟩ + σ G(x)` equals `σ`;
2. the even split `y = (1/2, 1/2)` is feasible with `S(y) = 3σ/4`, so `S(x) = 4/3 · S(y)` for every
   equilibrium `x`. -/
theorem section_6_2_affine_carbon_poa_sharp (σ : ℝ) (hσ : 0 < σ) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then σ * x ⟨(), 0⟩ else 0
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let S : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip + σ * N.G1 g0 x
    (N.WE1 τ g0 σ).Nonempty ∧ (∀ x ∈ N.WE1 τ g0 σ, N.G1 g0 x = 0 ∧ S x = σ) ∧
      ∃ y ∈ N.feasible, S y = 3 / 4 * σ ∧ ∀ x ∈ N.WE1 τ g0 σ, S x = 4 / 3 * S y := by sorry

end CarbonPricingTraffic
