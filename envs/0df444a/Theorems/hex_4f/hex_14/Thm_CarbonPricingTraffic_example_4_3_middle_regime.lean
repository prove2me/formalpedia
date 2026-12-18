-- Prove2me | Theorems.hex_4f.hex_14.Thm_CarbonPricingTraffic_example_4_3_middle_regime
-- name    : CarbonPricingTraffic.example_4_3_middle_regime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:36:00.729164+00:00
-- url     : https://prove2.me/theorems/4f14e6f4-806e-54ee-9c7a-395e1964c816
-- title:
--   Example 4.3: equilibria and total externality for intermediate prices $1/6\le\lambda\le1/2$
-- statement:
--   Consider the Braess-inspired network of Example 4.3 (Figure 2): nodes $s,v,w,t$, a single commodity with demand $2$, paths $p_0=(s,v,t)$, $p_1=(s,w,t)$, $p_2=(s,v,w,t)$, and edge costs $\tau_e+\lambda g_e$ with $(s,v),(w,t)$: $0+\lambda x_e$; $(v,t),(s,w)$: $0+\lambda\cdot\tfrac52$; $(v,w)$: $\tfrac14+\lambda\cdot0$. The source computes the equilibria for $\lambda>\tfrac12$ and $0<\lambda<\tfrac16$. This statement covers the intermediate regime.
--
--   Let $\tfrac16\le\lambda\le\tfrac12$ and $u=\dfrac1{4\lambda}\in[\tfrac12,\tfrac32]$. Then:
--
--   1. The flow with $x_{p_0}=x_{p_1}=u-\tfrac12$ and $x_{p_2}=3-2u$ is a Wardrop equilibrium at price $\lambda$ (all three paths have cost $5\lambda-\tfrac14$).
--   2. Every $x\in\mathrm{WE}(\lambda)$ has total externality
--   $$
--   G(x)=2u^2-5u+10 .
--   $$
--   3. In particular every equilibrium at $\lambda=\tfrac15$ has $G=\tfrac{55}8$.
--
--   Together with Example 4.3, this gives the complete equilibrium externality curve of Figure 2 (right): $G=7$ for $\lambda\le\tfrac16$, then $G$ decreases to its minimum $\tfrac{55}8$ at $\lambda=\tfrac15$, increases to $8$ at $\lambda=\tfrac12$, and stays $8$ for larger prices. On $[\tfrac16,\tfrac12]$ the total externality is first decreasing and then increasing.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 4.3 and Figure 2 (right panel: total externality as a function of the price), p. 26

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Example 4.3: the intermediate price regime** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Example 4.3 and the right panel of Figure 2, p. 26).
In the Braess-inspired network of Example 4.3, for every price `1/6 ≤ λ ≤ 1/2` put `u = 1/(4λ)`. Then
the flow sending `u - 1/2` units on each of the upper and lower paths and `3 - 2u` units on the zig-zag
path is a Wardrop equilibrium, and every `x ∈ WE(λ)` has total externality
`G(x) = 2u² - 5u + 10`. In particular `G = 7` at `λ = 1/6`, `G = 55/8 < 7` at `λ = 1/5` and `G = 8` at
`λ = 1/2`: on this interval the total externality first decreases and then increases. -/
theorem example_4_3_middle_regime :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 2, d_pos := fun _ => two_pos }
    -- paths: 0 = upper (s,v,t), 1 = lower (s,w,t), 2 = zig-zag (s,v,w,t)
    let xsv : N.Flow → ℝ := fun x => x ⟨(), 0⟩ + x ⟨(), 2⟩
    let xwt : N.Flow → ℝ := fun x => x ⟨(), 1⟩ + x ⟨(), 2⟩
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 3) = 2 then 1 / 4 else 0
    let g : Unit → N.Flow → N.Flow := fun _ x ip =>
      if (ip.2 : Fin 3) = 0 then xsv x + 5 / 2 else
        if (ip.2 : Fin 3) = 1 then 5 / 2 + xwt x else xsv x + xwt x
    (∀ t : ℝ, 1 / 6 ≤ t → t ≤ 1 / 2 →
      (fun ip => if (ip.2 : Fin 3) = 2 then 3 - 2 * (1 / (4 * t)) else 1 / (4 * t) - 1 / 2 : N.Flow)
          ∈ N.WE τ g (fun _ => t) ∧
        ∀ x ∈ N.WE τ g (fun _ => t),
          Inst.totalExt g () x = 2 * (1 / (4 * t)) ^ 2 - 5 * (1 / (4 * t)) + 10) ∧
      (∀ x ∈ N.WE τ g (fun _ => 1 / 5), Inst.totalExt g () x = 55 / 8) := by sorry

end CarbonPricingTraffic
