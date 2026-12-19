-- Prove2me | Theorems.hex_db.hex_23.Thm_CarbonPricingTraffic_section_7_elastic_braess_more_trips
-- name    : CarbonPricingTraffic.section_7_elastic_braess_more_trips
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:30:01.62201+00:00
-- url     : https://prove2.me/theorems/db2382bf-44d8-530f-8c8d-8b09658d045b
-- title:
--   Elastic demand in Braess' network: a carbon price increases road trips
-- statement:
--   Section 7 of the paper proposes extending the model to elastic road demand and calibrating it with observed demand elasticities. A natural expectation is that a carbon price, by making driving more expensive, reduces the number of road trips. This example shows that in Braess' network the opposite happens: the carbon price lowers the generalized cost of travel, so more trips are made, while emissions fall.
--
--   Braess' network has an upper path $P_0=s\,v\,t$, a lower path $P_1=s\,w\,t$ and a zigzag path $P_2=s\,v\,w\,t$. The path travel times are
--
--   $$
--   \tau_0=x_0+x_2+1,\qquad \tau_1=x_1+x_2+1,\qquad \tau_2=(x_0+x_2)+(x_1+x_2).
--   $$
--
--   Only the zigzag path emits: $g_2=1$ and $g_0=g_1=0$. At the carbon price $t$, the priced costs are $c^t_p=\tau_p+t\,g_p$, and the equilibrium cost of a flow $x$ is $\pi_t(x)=\min_p c^t_p(x)$. The demand for trips at generalized cost $u$ is $D(u)=3-u$. An *elastic-demand equilibrium at price $t$* is a flow $x$ together with a demand $d>0$ such that $x$ is a Wardrop equilibrium for demand $d$ and
--
--   $$
--   d=D(\pi_t(x))=3-\pi_t(x).
--   $$
--
--   The theorem states:
--
--   1. at $t=0$, an elastic-demand equilibrium exists, and every one has $d=1$ and $\pi_0=2$ (all traffic on the zigzag path);
--   2. at $t=1$, an elastic-demand equilibrium exists, and every one has $d=4/3$ and $\pi_1=5/3$ (the zigzag path unused).
--
--   So the carbon price lowers the generalized cost of travel from $2$ to $5/3$ and raises road demand from $1$ to $4/3$. Emissions, which come only from the zigzag path, drop from $1$ to $0$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), pp. 39-40: elastic road demand, observed demand elasticities; Example 6.1 / Figure 6 (Braess network), pp. 37-38

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Under elastic demand a carbon price can increase road traffic** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, pp. 39–40:
games with elastic road demand and observed demand elasticities; Braess network, Example 6.1 and
Figure 6, pp. 37–38). In Braess' network (paths: upper `0`, lower `1`, zigzag `2`; path costs
`x₀ + x₂ + 1`, `x₁ + x₂ + 1`, `x₀ + x₁ + 2x₂`) only the zigzag path emits (`g = 1`), and the
demand for trips is `D(u) = 3 − u` at generalized cost `u`. An elastic-demand equilibrium at the
carbon price `t` is a Wardrop equilibrium `x` for some demand `d > 0` with `d = D(π(x))`, where
`π(x)` is the minimum priced path cost. Then
1. at `t = 0` an elastic-demand equilibrium exists, and every one has `d = 1` and `π = 2`;
2. at `t = 1` an elastic-demand equilibrium exists, and every one has `d = 4/3` and `π = 5/3`.
So the carbon price lowers the generalized cost of travel and raises the number of road trips. -/
theorem section_7_elastic_braess_more_trips :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip =>
      if ip.2 = 0 then (x ⟨(), 0⟩ + x ⟨(), 2⟩) + 1
      else if ip.2 = 1 then 1 + (x ⟨(), 1⟩ + x ⟨(), 2⟩)
      else (x ⟨(), 0⟩ + x ⟨(), 2⟩) + (x ⟨(), 1⟩ + x ⟨(), 2⟩)
    let g0 : N.Path → ℝ := fun ip => if ip.2 = 2 then 1 else 0
    let c : ℝ → N.Flow → N.Flow := fun t => Inst.pricedCost τ (N.single g0) (fun _ => t)
    let π : ℝ → N.Flow → ℝ := fun t z => Finset.univ.inf' Finset.univ_nonempty
      (fun p : Fin 3 => c t z ⟨(), p⟩)
    let Eq : ℝ → ℝ → N.Flow → Prop := fun t d x =>
      ∃ hd : 0 < d, ({ N with d := fun _ => d, d_pos := fun _ => hd } : Inst).IsWardrop (c t) x ∧
        d = 3 - π t x
    ((∃ d x, Eq 0 d x) ∧ ∀ d x, Eq 0 d x → d = 1 ∧ π 0 x = 2) ∧
    ((∃ d x, Eq 1 d x) ∧ ∀ d x, Eq 1 d x → d = 4 / 3 ∧ π 1 x = 5 / 3) := by sorry

end CarbonPricingTraffic
