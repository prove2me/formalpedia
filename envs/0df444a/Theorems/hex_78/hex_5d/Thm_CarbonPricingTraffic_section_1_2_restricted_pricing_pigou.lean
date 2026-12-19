-- Prove2me | Theorems.hex_78.hex_5d.Thm_CarbonPricingTraffic_section_1_2_restricted_pricing_pigou
-- name    : CarbonPricingTraffic.section_1_2_restricted_pricing_pigou
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:14:00.110928+00:00
-- url     : https://prove2.me/theorems/785de7fe-f6f2-5ff2-b391-8ede3ed31392
-- title:
--   Restricted road pricing can be useless: Pigou with only the constant road tollable
-- statement:
--   Section 1.2 recalls road pricing schemes in which **only a given set of edges can be priced** (Verhoef; Hoefer, Olbrich and Skopalik; Harks et al.). In Pigou's network, the choice of priceable edge decides whether tolls help at all.
--
--   One commodity with demand $1$ chooses between two parallel roads:
--
--   1. a congestible road with travel time $z$ at load $z$;
--   2. a road with constant travel time $1$.
--
--   Let $T(x)=\sum_p\tau_p(x)x_p$ be the total travel time. Then:
--
--   1. **system optimum:** $T(y)\ge\tfrac34$ for every feasible flow $y$;
--   2. **pricing only the constant road is useless:** for every toll $\theta\ge0$ on the constant road, every Wardrop equilibrium of the tolled costs puts all flow on the congestible road and has $T=1$;
--   3. **pricing the congestible road works:** with toll $\tfrac12$ on the congestible road, the flow with $\tfrac12$ on each road is a Wardrop equilibrium and attains $T=\tfrac34$.
--
--   Tolling the uncongested alternative only pushes more traffic onto the congested road, which already carries everything. The restriction to a given set of priceable edges can therefore make the system optimum unreachable. This is why the choice of priced edges, or of a priced externality as in this paper, matters.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (Verhoef [57]; Hoefer et al. [29]; Harks et al. [27]: road pricing where only a given set of edges can be priced)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Restricted road pricing can be useless** (Verhoef; Hoefer, Olbrich and Skopalik; Harks et al.,
as cited in Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 1.2, p. 8: "computing road pricing schemes where only a given set of
edges can be priced"). In Pigou's network, one commodity with demand `1` chooses between a road with
travel time `z` at load `z` and a road with constant travel time `1`; the system optimum has total
travel time `3/4`. If only the constant road may be tolled, then for every toll `θ ≥ 0` every
Wardrop equilibrium of the tolled costs puts all flow on the congestible road and has total travel
time `1`. If instead the congestible road may be tolled, the toll `1/2` makes the system optimum
(`1/2` on each road, total travel time `3/4`) an equilibrium. -/
theorem section_1_2_restricted_pricing_pigou :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then x ⟨(), 0⟩ else 1
    let T : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    (∀ y ∈ N.feasible, 3 / 4 ≤ T y) ∧
    (∀ θ : ℝ, 0 ≤ θ → ∀ x : N.Flow,
      N.IsWardrop (fun y ip => τ y ip + if (ip.2 : Fin 2) = 0 then 0 else θ) x →
        x ⟨(), 0⟩ = 1 ∧ T x = 1) ∧
    ∃ xs : N.Flow, N.IsWardrop (fun y ip => τ y ip + if (ip.2 : Fin 2) = 0 then 1 / 2 else 0) xs ∧
      T xs = 3 / 4 := by sorry

end CarbonPricingTraffic
