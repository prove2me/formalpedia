-- Prove2me | Theorems.hex_bc.hex_66.Thm_CarbonPricingTraffic_section_7_demand_emission_paradox
-- name    : CarbonPricingTraffic.section_7_demand_emission_paradox
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:23:57.414218+00:00
-- url     : https://prove2.me/theorems/bc66e70e-e00d-5cdf-92bc-5e1447fff509
-- title:
--   Emission paradox: more demand, less equilibrium emission (Braess network)
-- statement:
--   The computational study of the paper holds travel demand fixed (Section 7). In path-separable networks, total emission at a fixed carbon price is nondecreasing in demand, so a price that keeps every equilibrium within budget at peak demand also does so at every lower demand (`section_7_robust_demand_separable`). This example shows that in general networks the opposite can happen: more demand can produce strictly less total emission, so peak-demand certificates are unsound.
--
--   Braess' network has nodes $s,v,w,t$ and edges
--
--   - $s\to v$ with travel time $x_{sv}$,
--   - $v\to t$ with travel time $1$,
--   - $s\to w$ with travel time $1$,
--   - $w\to t$ with travel time $x_{wt}$,
--   - $v\to w$ with travel time $0$.
--
--   The upper path $P_0=s\,v\,t$ and the lower path $P_1=s\,w\,t$ emit $1$ per unit of flow, and the zigzag path $P_2=s\,v\,w\,t$ emits $3$. At the carbon price $\lambda=1/4$ the priced path costs are
--
--   $$
--   c_0=x_0+x_2+\tfrac54,\qquad c_1=x_1+x_2+\tfrac54,\qquad c_2=x_0+x_1+2x_2+\tfrac34 .
--   $$
--
--   The theorem states:
--
--   1. for demand $1/2$, an equilibrium exists, and every equilibrium has total emission $G=3/2$ (all traffic uses the zigzag path);
--   2. for demand $1$, an equilibrium exists, and every equilibrium has total emission $G=1$ (the zigzag path is empty).
--
--   In particular, the budget $B=1$ is respected by every equilibrium at the peak demand $1$, yet violated by every equilibrium at the lower demand $1/2$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: fixed demand, robustness to uncertain parameters; Example 6.1 / Figure 6 (Braess network), pp. 37-38

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **An emission paradox: more demand, less emission — peak-demand certificates fail without
path-separability** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Section 7, p. 40, fixed travel demand and robustness to uncertain
parameters; Braess network, Example 6.1 and Figure 6, pp. 37–38). In Braess' network (edges
`s→v` time `x`, `v→t` time `1`, `s→w` time `1`, `w→t` time `x`, `v→w` time `0`) let the outer
paths `s v t` (index `0`) and `s w t` (index `1`) emit `1` per unit and the zigzag path
`s v w t` (index `2`) emit `3`. At the carbon price `λ = 1/4`, every equilibrium for demand `1/2`
has total emission `3/2`, whereas every equilibrium for the larger demand `1` has total emission
`1`; both equilibrium sets are nonempty. In particular the budget `B = 1` is respected by every
equilibrium at the peak demand `1` but violated at the smaller demand `1/2`. -/
theorem section_7_demand_emission_paradox :
    let N₁ : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 1 / 2, d_pos := fun _ => by norm_num }
    let N₂ : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 1, d_pos := fun _ => by norm_num }
    let τ : N₁.Flow → N₁.Flow := fun x ip =>
      if ip.2 = 0 then (x ⟨(), 0⟩ + x ⟨(), 2⟩) + 1
      else if ip.2 = 1 then 1 + (x ⟨(), 1⟩ + x ⟨(), 2⟩)
      else (x ⟨(), 0⟩ + x ⟨(), 2⟩) + (x ⟨(), 1⟩ + x ⟨(), 2⟩)
    let g0 : N₁.Path → ℝ := fun ip => if ip.2 = 2 then 3 else 1
    (N₁.WE1 τ g0 (1 / 4)).Nonempty ∧ (∀ x ∈ N₁.WE1 τ g0 (1 / 4), N₁.G1 g0 x = 3 / 2) ∧
    (N₂.WE1 τ g0 (1 / 4)).Nonempty ∧ (∀ y ∈ N₂.WE1 τ g0 (1 / 4), N₂.G1 g0 y = 1) := by sorry

end CarbonPricingTraffic
