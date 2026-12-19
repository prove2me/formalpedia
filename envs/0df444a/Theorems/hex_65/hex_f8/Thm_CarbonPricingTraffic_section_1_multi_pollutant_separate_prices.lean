-- Prove2me | Theorems.hex_65.hex_f8.Thm_CarbonPricingTraffic_section_1_multi_pollutant_separate_prices
-- name    : CarbonPricingTraffic.section_1_multi_pollutant_separate_prices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:36:15.630058+00:00
-- url     : https://prove2.me/theorems/65f8c301-4d35-548e-989b-49c892a6e300
-- title:
--   Multiple pollutants: a single weighted price can fail where separate prices succeed
-- statement:
--   Section 1 of the paper (p. 4) notes that traffic simulations trace several pollutants, and that the model with $|J|>1$ "allows introducing separate prices for the emission of these exhausts". This example shows that separate prices can be genuinely necessary. A single price on a fixed weighted aggregate of the pollutants, such as a CO$_2$-equivalent index, may fail to meet budgets that separate prices meet.
--
--   One commodity with demand $1$ chooses between two routes:
--
--   1. route $0$, with travel time $0$, emits one unit of pollutant $0$ per unit of flow;
--   2. route $1$, with travel time $1$, emits one unit of pollutant $1$ per unit of flow.
--
--   Both pollutants have the budget $B_0=B_1=1/2$. Under a price vector $\lambda=(\lambda_0,\lambda_1)$, the priced route costs are $\lambda_0$ and $1+\lambda_1$. The theorem states:
--
--   1. the separate prices $\lambda=(1,0)$ implement the budgets: some Wardrop equilibrium respects both budgets;
--   2. for fixed nonnegative weights $w=(w_0,w_1)$, a single price $l\ge0$ on the weighted aggregate, i.e. the price vector $\lambda=l\,w$, implements the budgets if and only if
--
--   $$
--   w_1<w_0 .
--   $$
--
--   In particular, equal weights, a common price per unit of either pollutant, never implement these budgets. Both budgets force the even split, which requires the two priced costs to coincide. A price proportional to $w$ can achieve this only if it raises the cost of the fast route more than that of the slow one.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4 (Pricing multiple pollutants, |J| > 1 separate prices); Definition 2.2 (p. 9)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Pricing multiple pollutants: separate prices can be necessary** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4,
"Pricing multiple pollutants … A straightforward generalization of the carbon pricing setting
with |J| > 1 allows introducing separate prices for the emission of these exhausts";
Definition 2.2, p. 9). One commodity of demand `1` chooses between route `0` (travel time `0`,
emitting one unit of pollutant `0`) and route `1` (travel time `1`, emitting one unit of
pollutant `1`); both pollutants have the budget `1/2`. Then
1. the separate prices `λ = (1, 0)` implement the budgets: some equilibrium respects both;
2. a single price on a weighted aggregate, i.e. a price vector `l · w` with fixed weights
   `w ≥ 0` and `l ≥ 0`, implements the budgets if and only if `w₁ < w₀`; in particular equal
   weights (a common "CO₂-equivalent" price for both pollutants) never do. -/
theorem section_1_multi_pollutant_separate_prices :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if ip.2 = 0 then 0 else 1
    let g : Fin 2 → N.Flow → N.Flow := fun j _ ip => if ip.2 = j then 1 else 0
    let B : Fin 2 → ℝ := fun _ => 1 / 2
    (∃ x ∈ N.WE τ g (fun j => if j = 0 then 1 else 0), N.Respects g B x) ∧
    ∀ w : Fin 2 → ℝ, (∀ j, 0 ≤ w j) →
      ((∃ l : ℝ, 0 ≤ l ∧ ∃ x ∈ N.WE τ g (fun j => l * w j), N.Respects g B x) ↔ w 1 < w 0) := by sorry

end CarbonPricingTraffic
