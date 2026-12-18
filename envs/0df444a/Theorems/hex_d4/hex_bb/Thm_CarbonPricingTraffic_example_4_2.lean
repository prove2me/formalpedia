-- Prove2me | Theorems.hex_d4.hex_bb.Thm_CarbonPricingTraffic_example_4_2
-- name    : CarbonPricingTraffic.example_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:43:04.066397+00:00
-- url     : https://prove2.me/theorems/d4bb54bc-1ca7-59f2-b3b4-081eaaa652a9
-- title:
--   Example 4.2: at one price, equilibria with every total externality in $[0,d]$
-- statement:
--   Consider a single commodity with total demand $d>0$ that can use two parallel edges $e_1,e_2$, with one externality class and constant travel times and externalities:
--   $$
--   \tau_{e_1}\equiv1,\ g_{e_1}=0,\qquad \tau_{e_2}\equiv0,\ g_{e_2}=1 .
--   $$
--   The priced costs are $c^\lambda_{e_1}=1$ and $c^\lambda_{e_2}=\lambda$, and the total externality of a flow is $G(x)=x_{e_2}$.
--
--   **Claim (Example 4.2).** For the price $\lambda=1$:
--
--   1. every feasible flow (every split of the demand between $e_1$ and $e_2$) is a Wardrop equilibrium, i.e. $WE(1)=F$;
--   2. the total externalities of these equilibria fill the whole interval:
--   $$
--   \{G(x): x\in WE(1)\}=[0,d] .
--   $$
--
--   The example shows that even with a convex potential, equilibria at the same price can have different total externality. This is why the monotonicity of Lemma 4.1 is stated across strictly different prices.
--
--   **Formalization Note.** The instance is built inline: one commodity (`Unit`) with path set `Fin 2`, where path $0$ is $e_1$ and path $1$ is $e_2$. The demand $d$ is a parameter with $d>0$. `WE1` and `G1` are the platform's single-class equilibrium set and total externality.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 4.2, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Example 4.2** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Example 4.2, p. 25). Two parallel edges: `e₁` with constant travel time `1` and
externality `0`, `e₂` with travel time `0` and externality `1`, total demand `d > 0`. For the price
`λ = 1` every feasible flow (every split) is a Wardrop equilibrium, and the total externality of
these equilibria ranges over the whole interval `[0, d]`. -/
theorem example_4_2 (D : ℝ) (hD : 0 < D) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => D, d_pos := fun _ => hD }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    N.WE1 τ g0 1 = N.feasible ∧ N.G1 g0 '' N.WE1 τ g0 1 = Set.Icc 0 D := by sorry

end CarbonPricingTraffic
