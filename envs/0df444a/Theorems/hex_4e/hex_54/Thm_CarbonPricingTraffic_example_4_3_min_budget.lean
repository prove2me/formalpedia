-- Prove2me | Theorems.hex_4e.hex_54.Thm_CarbonPricingTraffic_example_4_3_min_budget
-- name    : CarbonPricingTraffic.example_4_3_min_budget
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:38:16.120637+00:00
-- url     : https://prove2.me/theorems/4e54cc26-622b-5312-bf2c-88d2cfb774f6
-- title:
--   Example 4.3: the minimum feasible budget is $55/8$
-- statement:
--   Consider the Braess-inspired network of Example 4.3. It has one commodity with demand $2$ from $s$ to $t$ and three paths: the upper path $(s,v,t)$, the lower path $(s,w,t)$, and the zig-zag path $(s,v,w,t)$. Let $a$, $b$, $c\ge0$ be the flows on these paths, with $a+b+c=2$. The externalities are $g_{sv}(x)=x_{sv}$, $g_{wt}(x)=x_{wt}$, and $5/2$ on the edges $(v,t)$ and $(s,w)$. The total externality is therefore
--   $$
--   G=(a+c)^2+(b+c)^2+\tfrac52(a+b).
--   $$
--   Then:
--   1. every feasible flow satisfies $G\ge 55/8$;
--   2. equality holds for $a=b=3/4$ and $c=1/2$, so the minimum feasible budget is $B_{\min}=55/8<7$;
--   3. every equilibrium at a price $\lambda>1/2$ has $G=8=\tfrac{64}{55}\,B_{\min}$.
--
--   The minimum is the value attained by the equilibrium at $\lambda=1/5$, the bottom of the dip in Figure 2. The ratio $64/55$ at high prices lies below the price-of-anarchy factor $4/3=1/(1-\beta(1))$ for affine externalities, consistent with the high-price guarantee for polynomial externalities.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 4.3 and Figure 2 (p. 26)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Example 4.3: the minimum feasible budget is `55/8`** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 4.3 and Figure 2, p. 26). In
the Braess-inspired network of Example 4.3, every feasible flow has total externality at least `55/8`,
with equality for the flow sending `3/4` units on each of the upper and lower paths and `1/2` unit on
the zig-zag path; so `B_min = 55/8 < 7`. Every equilibrium at a price `λ > 1/2` has `G = 8`, i.e.
`64/55` times the minimum. -/
theorem example_4_3_min_budget :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 2, d_pos := fun _ => two_pos }
    -- paths: 0 = upper (s,v,t), 1 = lower (s,w,t), 2 = zig-zag (s,v,w,t)
    let xsv : N.Flow → ℝ := fun x => x ⟨(), 0⟩ + x ⟨(), 2⟩
    let xwt : N.Flow → ℝ := fun x => x ⟨(), 1⟩ + x ⟨(), 2⟩
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 3) = 2 then 1 / 4 else 0
    let g : Unit → N.Flow → N.Flow := fun _ x ip =>
      if (ip.2 : Fin 3) = 0 then xsv x + 5 / 2 else
        if (ip.2 : Fin 3) = 1 then 5 / 2 + xwt x else xsv x + xwt x
    let ystar : N.Flow := fun ip => if (ip.2 : Fin 3) = 2 then 1 / 2 else 3 / 4
    ystar ∈ N.feasible ∧ Inst.totalExt g () ystar = 55 / 8 ∧
      (∀ x ∈ N.feasible, 55 / 8 ≤ Inst.totalExt g () x) ∧
      ∀ t : ℝ, 1 / 2 < t → ∀ x ∈ N.WE τ g (fun _ => t),
        Inst.totalExt g () x = 64 / 55 * (55 / 8) := by sorry

end CarbonPricingTraffic
