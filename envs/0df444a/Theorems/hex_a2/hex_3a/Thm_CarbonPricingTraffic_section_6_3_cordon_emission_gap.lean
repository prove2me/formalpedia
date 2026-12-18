-- Prove2me | Theorems.hex_a2.hex_3a.Thm_CarbonPricingTraffic_section_6_3_cordon_emission_gap
-- name    : CarbonPricingTraffic.section_6_3_cordon_emission_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:21:11.374008+00:00
-- url     : https://prove2.me/theorems/a23ae1b4-3f54-5066-9ac1-d1ae7ed8c2a5
-- title:
--   Cordon pricing cannot reach the minimum city-center emission
-- statement:
--   Under **cordon pricing** (Section 6.3) a driver pays a fixed fee $t$ whenever the chosen route uses the city center: $g_{i,p}=1$ if $p$ uses a center edge and $g_{i,p}=0$ otherwise. Consider a single commodity with demand $1$ whose origin or destination lies inside the cordon, so both of its routes pay the fee. Route 1 is fast (travel time $0$) and causes city-center emission $2$. Route 2 is slower (travel time $1$) and causes city-center emission $1$. Write $E_C(x)=2x_1+x_2$ for the city-center emission. Then:
--
--   1. for every cordon price $t$, Wardrop equilibria exist, and every equilibrium $x$ has $E_C(x)=2$;
--   2. the minimum feasible city-center emission is $\min_{y\in F}E_C(y)=1$, attained by $y=(0,1)$;
--   3. if city-center **emissions** are priced instead, at any price $t>1$, every Wardrop equilibrium $x$ attains this minimum, $E_C(x)=1$.
--
--   This is the mechanism behind the observation in Section 6.3: the minimum feasible city-center emission is much lower than what cordon pricing achieves, because much of the center's emission comes from users whose origin or destination lies inside the cordon. A cordon fee is the same on every route of such users and cannot steer them. An emission-based price can.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.3, pp. 37-39 (path-based cordon externality; minimum feasible city-center emission much lower than achievable by cordon pricing)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Cordon pricing cannot reach the minimum city-center emission** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.3, p. 39: "the minimum
feasible emission in the city center is much lower (even with fixed demands) than what is
achievable through means of cordon pricing. This implies that ... a big share of carbon emission in
the city center stems from users whose origin or destination lies in the city center"). One
commodity with demand `1` lies inside the cordon, so both of its routes pay the cordon fee
(`g_{i,p} = 1`): a fast route (travel time `0`) with city-center emission `2`, and a slower route
(travel time `1`) with city-center emission `1`. Then
1. for every cordon price `t`, Wardrop equilibria exist, and every one of them has city-center
   emission `2`;
2. the minimum feasible city-center emission is `1`;
3. pricing city-center emissions instead, at any price `t > 1`, every Wardrop equilibrium attains
   this minimum `1`. -/
theorem section_6_3_cordon_emission_gap :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let cord : N.Path → ℝ := fun _ => 1
    let emC : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 2 else 1
    (∀ t : ℝ, (N.WE1 τ cord t).Nonempty ∧ ∀ x ∈ N.WE1 τ cord t, N.G1 emC x = 2) ∧
      (∃ y ∈ N.feasible, N.G1 emC y = 1) ∧ (∀ y ∈ N.feasible, 1 ≤ N.G1 emC y) ∧
      ∀ t : ℝ, 1 < t → ∀ x ∈ N.WE1 τ emC t, N.G1 emC x = 1 := by sorry

end CarbonPricingTraffic
