-- Prove2me | Theorems.hex_bf.hex_e5.Thm_CarbonPricingTraffic_example_4_3_optimal_price
-- name    : CarbonPricingTraffic.example_4_3_optimal_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:25:01.404908+00:00
-- url     : https://prove2.me/theorems/bfe5e0cd-0577-580d-bca5-381db27ff1e9
-- title:
--   Example 4.3: $G\ge 55/8$ at all positive prices, with equality iff $\lambda=1/5$
-- statement:
--   In the Braess-inspired network of Example 4.3, with total externality $G$, consider any price $\lambda>0$ and any equilibrium $x\in\mathrm{WE}(\lambda)$. Then
--   $$
--   G(x)\ \ge\ \frac{55}{8}=B_{\min},\qquad\text{and}\qquad G(x)=\frac{55}{8}\iff\lambda=\frac15 .
--   $$
--
--   So the minimum feasible budget $B_{\min}=55/8$ is implementable, but only at the single intermediate price $\lambda=1/5$, the bottom of the dip in Figure 2. Every other positive price gives a strictly larger externality: $7$ for $\lambda<1/6$, the value $2u^2-5u+10$ with $u=1/(4\lambda)$ for $1/6\le\lambda\le1/2$, and $8$ for $\lambda>1/2$. This sharpens the conclusion of Example 4.3 that raising the price can be counterproductive. Here the optimal carbon price is interior, and every larger price is strictly worse.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 4.3 and Figure 2 (p. 26)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Example 4.3: the externality-minimal price is `λ = 1/5`** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 4.3 and Figure 2, p. 26). In
the Braess-inspired network of Example 4.3, every equilibrium at every positive price has total
externality at least `55/8`, the minimum feasible budget, and equality holds exactly at the price
`λ = 1/5`. Thus the minimum feasible budget is implementable, but only at one intermediate price;
larger prices are strictly worse. -/
theorem example_4_3_optimal_price :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 2, d_pos := fun _ => two_pos }
    -- paths: 0 = upper (s,v,t), 1 = lower (s,w,t), 2 = zig-zag (s,v,w,t)
    let xsv : N.Flow → ℝ := fun x => x ⟨(), 0⟩ + x ⟨(), 2⟩
    let xwt : N.Flow → ℝ := fun x => x ⟨(), 1⟩ + x ⟨(), 2⟩
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 3) = 2 then 1 / 4 else 0
    let g : Unit → N.Flow → N.Flow := fun _ x ip =>
      if (ip.2 : Fin 3) = 0 then xsv x + 5 / 2 else
        if (ip.2 : Fin 3) = 1 then 5 / 2 + xwt x else xsv x + xwt x
    ∀ t : ℝ, 0 < t → ∀ x ∈ N.WE τ g (fun _ => t),
      55 / 8 ≤ Inst.totalExt g () x ∧ (Inst.totalExt g () x = 55 / 8 ↔ t = 1 / 5) := by sorry

end CarbonPricingTraffic
