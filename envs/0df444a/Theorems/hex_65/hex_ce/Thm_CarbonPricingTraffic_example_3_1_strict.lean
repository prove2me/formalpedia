-- Prove2me | Theorems.hex_65.hex_ce.Thm_CarbonPricingTraffic_example_3_1_strict
-- name    : CarbonPricingTraffic.example_3_1_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:27:41.530208+00:00
-- url     : https://prove2.me/theorems/65ce2bce-ce5d-5bba-a8b7-263420d44e49
-- title:
--   Example 3.1: every budget $B>1/2$ is strictly implementable at $\lambda=\max(1,1/(2B-1))$
-- statement:
--   Consider the network of Example 3.1. It has two parallel links $e_1$, $e_2$, a single commodity with demand $1$, travel times $\tau_{e_1}\equiv0$ and $\tau_{e_2}\equiv1$, and externalities $g_{e}(x)=x_e$, so that $G(x)=x_{e_1}^2+x_{e_2}^2$. For every budget $B>1/2$ and the price
--   $$
--   \lambda=\max\Big(1,\ \frac1{2B-1}\Big),
--   $$
--   every equilibrium $x\in\mathrm{WE}(\lambda)$ satisfies $G(x)\le B$. Consequently, every budget $B>1/2$ is **strictly implementable**.
--
--   Example 3.1 shows that the feasible budget $B=1/2$ is not implementable, and remarks that every strictly feasible budget is implementable in this network. This result strengthens that remark to strict implementability, with an explicit price. It uses the equilibrium curve $x_{e_1}(\lambda)=\frac{1+\lambda}{2\lambda}$, whose externality is $G=\frac12+\frac1{2\lambda^2}$ for $\lambda\ge1$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 3.1 and the following remark (p. 12)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Example 3.1: every budget above `1/2` is strictly implementable** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 3.1 and the remark
after it, p. 12). In the two-link network of Example 3.1 (`τ_{e₁} = 0`, `τ_{e₂} = 1`, `g_e(x) = x_e`,
demand `1`), for every `B > 1/2` the price `λ = max(1, 1/(2B − 1))` has a unique equilibrium, and it
respects `B`; so `B` is strictly implementable, whereas `B = 1/2` is not even implementable. -/
theorem example_3_1_strict :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let g : Unit → N.Flow → N.Flow := fun _ x => x
    ∀ B : ℝ, 1 / 2 < B →
      (∀ x ∈ N.WE τ g (fun _ => max 1 (1 / (2 * B - 1))), Inst.totalExt g () x ≤ B) ∧
      N.StrictlyImplementable τ g (fun _ => B) := by sorry

end CarbonPricingTraffic
