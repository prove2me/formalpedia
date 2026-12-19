-- Prove2me | Theorems.hex_86.hex_3c.Thm_CarbonPricingTraffic_section_3_2_polynomial_carbon_poa_sharp
-- name    : CarbonPricingTraffic.section_3_2_polynomial_carbon_poa_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:46:24.984771+00:00
-- url     : https://prove2.me/theorems/863ceae5-5003-59c9-b307-f487293f27b4
-- title:
--   The polynomial carbon-pricing bound $1/(1-\beta(d))$ is attained
-- statement:
--   Fix a degree $d\ge1$ and a carbon price $\sigma>0$. A single commodity with demand $1$ chooses between two parallel roads:
--
--   1. a **clean congestible** road with travel time $\sigma z^d$ at load $z$ and emission factor $0$;
--   2. an **uncongested polluting** road with travel time $0$ and emission factor $1$.
--
--   Let $S(x)=\sum_p\tau_p(x)x_p+\sigma G(x)$ be the carbon-inclusive social cost, and recall
--   $$\beta(d)=\frac{d}{(d+1)^{(d+1)/d}}.$$
--   Then:
--
--   1. Wardrop equilibria under the carbon price $\sigma$ exist, and every equilibrium $x$ sends all traffic on the clean road, with $S(x)=\sigma$;
--   2. the flow $y$ sending $s=(d+1)^{-1/d}$ on the clean road and $1-s$ on the polluting road is feasible with $S(y)=(1-\beta(d))\,\sigma$. Hence
--   $$S(x)=\frac{1}{1-\beta(d)}\,S(y)\qquad\text{for every equilibrium }x.$$
--
--   So the factor $1/(1-\beta(d))$ for polynomial travel times of degree $d$ under a carbon price at the social cost of carbon is tight for every degree and every price. For $d=1$ it is $4/3$, and for $d=4$ about $2.151$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.1, p. 7 (classical PoA factor 1/(1-beta(d))); Corollary 4.3, p. 23 (beta(d)); carbon pricing model, Section 1, p. 4; Pigou example

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **The polynomial bound `1/(1 − β(d))` under carbon pricing is attained** (sharpness of the
price-of-anarchy factor `1/(1 − β(d))`, `β(d) = d/(d+1)^{(d+1)/d}`, recalled in Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.1, p. 7, and
Corollary 4.3, p. 23, in the carbon-pricing setting of Section 1, p. 4). Fix a degree `d ≥ 1` and a
carbon price `σ > 0`. One commodity with demand `1` chooses between a clean congestible road (travel
time `σ z^d` at load `z`, emission `0`) and an uncongested polluting road (travel time `0`,
emission `1`); let `S(x) = ⟨τ(x), x⟩ + σ G(x)`. Then
1. Wardrop equilibria under the carbon price `σ` exist, and every one of them has `S(x) = σ`;
2. the flow `y` sending `s = (d+1)^{−1/d}` on the clean road is feasible with
   `S(y) = (1 − β(d)) σ`, so `S(x) = 1/(1 − β(d)) · S(y)` for every equilibrium `x`. -/
theorem section_3_2_polynomial_carbon_poa_sharp (d : ℕ) (hd : 1 ≤ d) (σ : ℝ) (hσ : 0 < σ) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then σ * x ⟨(), 0⟩ ^ d else 0
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let S : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip + σ * N.G1 g0 x
    (N.WE1 τ g0 σ).Nonempty ∧ (∀ x ∈ N.WE1 τ g0 σ, S x = σ) ∧
      ∃ y ∈ N.feasible, S y = (1 - betaFn d) * σ ∧
        ∀ x ∈ N.WE1 τ g0 σ, S x = 1 / (1 - betaFn d) * S y := by sorry

end CarbonPricingTraffic
