-- Prove2me | Theorems.hex_92.hex_49.Thm_CarbonPricingTraffic_example_4_3_zero_price
-- name    : CarbonPricingTraffic.example_4_3_zero_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:22:38.160971+00:00
-- url     : https://prove2.me/theorems/924954b0-d22e-5056-9597-d08ff0fa1d38
-- title:
--   Example 4.3 at price $0$: $\{G(x):x\in\mathrm{WE}(0)\}=[7,9]$
-- statement:
--   Consider the Braess-inspired network of Example 4.3. It has one commodity with demand $2$ and three paths: upper $(s,v,t)$, lower $(s,w,t)$, and zig-zag $(s,v,w,t)$, with flows $a$, $b$, $c$. The travel time is $1/4$ on the zig-zag path and $0$ on the other two. The total externality is
--   $$
--   G=(a+c)^2+(b+c)^2+\tfrac52(a+b).
--   $$
--   At price $\lambda=0$:
--   1. the Wardrop equilibria are exactly the feasible flows with $c=0$, i.e. all splits $a+b=2$ between the upper and lower paths;
--   2. the total externalities of these equilibria fill the whole interval
--   $$
--   \{G(x):x\in\mathrm{WE}(0)\}=[7,9].
--   $$
--
--   So at price zero, travel times alone do not determine the externality: it ranges from $7$ (the even split) to $9$ (all flow on one outer path). By Example 4.3, every price $0<\lambda<1/6$ already selects the unique equilibrium with $G=7$, so the curve in Figure 2 starts at the value $7$ selected by any positive price.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 4.3 and Figure 2 (p. 26)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Example 4.3 at price `0`: the total externality is not determined** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 4.3 and Figure 2,
p. 26). In the Braess-inspired network of Example 4.3, the Wardrop equilibria at price `λ = 0` are
exactly the feasible flows that do not use the zig-zag path, and their total externalities fill the
whole interval `[7, 9]`. In contrast, every price `0 < λ < 1/6` has a unique equilibrium, with
`G = 7`. -/
theorem example_4_3_zero_price :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 2, d_pos := fun _ => two_pos }
    -- paths: 0 = upper (s,v,t), 1 = lower (s,w,t), 2 = zig-zag (s,v,w,t)
    let xsv : N.Flow → ℝ := fun x => x ⟨(), 0⟩ + x ⟨(), 2⟩
    let xwt : N.Flow → ℝ := fun x => x ⟨(), 1⟩ + x ⟨(), 2⟩
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 3) = 2 then 1 / 4 else 0
    let g : Unit → N.Flow → N.Flow := fun _ x ip =>
      if (ip.2 : Fin 3) = 0 then xsv x + 5 / 2 else
        if (ip.2 : Fin 3) = 1 then 5 / 2 + xwt x else xsv x + xwt x
    N.WE τ g (fun _ => 0) = {x | x ∈ N.feasible ∧ x ⟨(), 2⟩ = 0} ∧
      Inst.totalExt g () '' N.WE τ g (fun _ => 0) = Set.Icc 7 9 := by sorry

end CarbonPricingTraffic
