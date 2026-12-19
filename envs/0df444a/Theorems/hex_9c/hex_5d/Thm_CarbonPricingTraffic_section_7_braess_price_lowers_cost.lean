-- Prove2me | Theorems.hex_9c.hex_5d.Thm_CarbonPricingTraffic_section_7_braess_price_lowers_cost
-- name    : CarbonPricingTraffic.section_7_braess_price_lowers_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:30:31.612484+00:00
-- url     : https://prove2.me/theorems/9c5d5ade-fb32-5b79-a724-fb1d6f304123
-- title:
--   In a Braess network a carbon price lowers every traveller's cost
-- statement:
--   On networks of parallel roads, a carbon price can only raise the travellers' equilibrium cost ([monotonicity on parallel roads](p2m:theorem/e6329392-40e3-5975-8290-ae25bc6d8ee3)). The paper's Example 6.1 shows that in a Braess-type network the total travel time can *decrease* with the price. This theorem shows the stronger distributional statement, which Section 7 lists among the natural next questions: a price can lower the cost of **every** traveller, including what they pay, even before any revenue is recycled.
--
--   **Instance (Braess network).** One unit of demand travels from $s$ to $t$ on three paths. With loads $\ell_{sv}=x_0+x_2$ and $\ell_{wt}=x_1+x_2$, the travel times are:
--
--   | path | route | travel time | emission |
--   |---|---|---|---|
--   | 0 | $s\to v\to t$ | $\ell_{sv}+1$ | $0$ |
--   | 1 | $s\to w\to t$ | $1+\ell_{wt}$ | $0$ |
--   | 2 | $s\to v\to w\to t$ | $\ell_{sv}+\ell_{wt}$ | $1$ |
--
--   Only the bridge $v\to w$ emits.
--
--   **Theorem.**
--
--   1. At price $\lambda=0$, every Wardrop equilibrium is $x=(0,0,1)$, and the used path has cost $2$; such an equilibrium exists.
--   2. At price $\lambda=\tfrac12$, every Wardrop equilibrium is $x=(\tfrac12,\tfrac12,0)$, and every path has cost $\tfrac32$ (travel time plus carbon payment); such an equilibrium exists.
--
--   So raising the price from $0$ to $\tfrac12$ lowers every traveller's generalized cost from $2$ to $\tfrac32$ and the emission from $1$ to $0$. The price removes the Braess paradox: it deters use of the bridge, whose presence made everyone worse off.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 6.1 and Figure 6, pp. 37-39 (Braess-inspired network), and Section 7, p. 40 (distributional effects of pricing)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **In a Braess network a carbon price can lower every traveller's cost** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 6.1,
p. 37, the Braess-inspired network of Figure 6, and Section 7, p. 40, "distributional effects of
pricing"). Braess network with demand `1`: path `0` is `s→v→t` with travel time `ℓ_{sv} + 1`, path
`1` is `s→w→t` with travel time `1 + ℓ_{wt}`, path `2` is `s→v→w→t` with travel time
`ℓ_{sv} + ℓ_{wt}`, where `ℓ_{sv} = x_0 + x_2` and `ℓ_{wt} = x_1 + x_2`; only the bridge `v→w` emits
(`g = (0, 0, 1)`). At price `0` every Wardrop equilibrium is `x = (0, 0, 1)` and every used path has
cost `2`; at price `1/2` every Wardrop equilibrium is `x = (1/2, 1/2, 0)` and every path has cost
`3/2`. Raising the price thus lowers the equilibrium cost of all travellers, payment included,
from `2` to `3/2`, and lowers the emission from `1` to `0`. -/
theorem section_7_braess_price_lowers_cost :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip =>
      if (ip.2 : Fin 3) = 0 then x ⟨(), 0⟩ + x ⟨(), 2⟩ + 1
      else if (ip.2 : Fin 3) = 1 then 1 + (x ⟨(), 1⟩ + x ⟨(), 2⟩)
      else (x ⟨(), 0⟩ + x ⟨(), 2⟩) + (x ⟨(), 1⟩ + x ⟨(), 2⟩)
    let g : N.Path → ℝ := fun ip => if (ip.2 : Fin 3) = 2 then 1 else 0
    (∀ x ∈ N.WE1 τ g 0, x ⟨(), 0⟩ = 0 ∧ x ⟨(), 1⟩ = 0 ∧ x ⟨(), 2⟩ = 1 ∧
      ∀ p : Fin 3, 0 < x ⟨(), p⟩ → τ x ⟨(), p⟩ + 0 * g ⟨(), p⟩ = 2) ∧
    (N.WE1 τ g 0).Nonempty ∧
    (∀ x ∈ N.WE1 τ g (1 / 2), x ⟨(), 0⟩ = 1 / 2 ∧ x ⟨(), 1⟩ = 1 / 2 ∧ x ⟨(), 2⟩ = 0 ∧
      ∀ p : Fin 3, τ x ⟨(), p⟩ + 1 / 2 * g ⟨(), p⟩ = 3 / 2) ∧
    (N.WE1 τ g (1 / 2)).Nonempty := by sorry

end CarbonPricingTraffic
