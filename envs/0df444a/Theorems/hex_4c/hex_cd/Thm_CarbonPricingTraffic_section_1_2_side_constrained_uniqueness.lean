-- Prove2me | Theorems.hex_4c.hex_cd.Thm_CarbonPricingTraffic_section_1_2_side_constrained_uniqueness
-- name    : CarbonPricingTraffic.section_1_2_side_constrained_uniqueness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:10:35.68176+00:00
-- url     : https://prove2.me/theorems/4ccd032b-d959-5c2f-b6c3-ba7d48e574a6
-- title:
--   Uniqueness of side-constrained equilibria (flows, or edge loads for separable costs)
-- statement:
--   This theorem complements the characterization and existence of side-constrained traffic equilibria (Larsson and Patriksson, cited in Section 1.2, p. 8) with uniqueness statements. They are in the spirit of Smith's uniqueness results for monotone variational inequalities, also cited in Section 1.2.
--
--   **Setting.** Let $E$ be a finite set of edges with capacities $C_e$, and write $e\in p$ if path $p$ of commodity $i$ uses edge $e$. The load of edge $e$ under a flow $z$ is $z_e=\sum_{(i,p):\,e\in p}z_{i,p}$. For a cost map $c$, call $x$ a *side-constrained equilibrium* if it satisfies three conditions:
--
--   - $x$ is feasible;
--   - $x_e\le C_e$ for all $e$;
--   - for every feasible $y$ with $y_e\le C_e$ for all $e$,
--   $$\langle c(x),x\rangle\le\langle c(x),y\rangle .$$
--
--   **Statement.**
--
--   1. If $c$ is strictly monotone on the feasible set, that is $\langle c(x)-c(y),x-y\rangle>0$ for distinct feasible $x,y$, then there is at most one side-constrained equilibrium.
--   2. If $c$ is edge-additive, $c_{i,p}(z)=\sum_{e\in p}h_e(z_e)$, with strictly increasing edge costs $h_e$, then any two side-constrained equilibria have the same edge loads.
--
--   Part 2 covers the separable BPR travel times of the computational study, possibly with constant carbon prices added to them. In that case, the capacity-constrained equilibrium edge loads, and hence the total emissions $\sum_e g_ex_e$, are uniquely determined, even though path flows and capacity tolls need not be.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2 (Related work), p. 8: Larsson and Patriksson [37] (side constrained traffic equilibria) and Smith [54] (uniqueness for monotone variational inequalities)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Uniqueness of side-constrained equilibria** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8, citing Larsson and Patriksson,
"Side constrained traffic equilibrium models", and Smith's uniqueness results for monotone
variational inequalities). Let `E` be a finite set of edges with capacities `C_e`, `uses (i,p) e`
say that path `p` of commodity `i` uses `e`, and `x_e` the load of edge `e`. Call `x` a
side-constrained equilibrium for costs `c` if `x` is feasible, respects all capacities, and
`⟨c(x), x⟩ ≤ ⟨c(x), y⟩` for every feasible `y` respecting all capacities.
1. If `c` is strictly monotone on the feasible set, there is at most one side-constrained
   equilibrium.
2. If `c` is edge-additive, `c_{i,p}(z) = ∑_{e ∈ p} h_e(z_e)`, with strictly increasing `h_e`, then any
   two side-constrained equilibria have the same edge loads. -/
theorem section_1_2_side_constrained_uniqueness (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (C : E → ℝ) :
    let load : N.Flow → E → ℝ := fun z e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), z ip
    let SCE : (N.Flow → N.Flow) → N.Flow → Prop := fun c x => x ∈ N.feasible ∧
      (∀ e, load x e ≤ C e) ∧
      ∀ y ∈ N.feasible, (∀ e, load y e ≤ C e) → ∑ ip, c x ip * x ip ≤ ∑ ip, c x ip * y ip
    (∀ c : N.Flow → N.Flow,
      (∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y → 0 < ∑ ip, (c x ip - c y ip) * (x ip - y ip)) →
      ∀ x y, SCE c x → SCE c y → x = y) ∧
    ∀ h : E → ℝ → ℝ, (∀ e, StrictMono (h e)) →
      ∀ x y, SCE (fun z ip => ∑ e ∈ Finset.univ.filter (uses ip), h e (load z e)) x →
        SCE (fun z ip => ∑ e ∈ Finset.univ.filter (uses ip), h e (load z e)) y →
        ∀ e, load x e = load y e := by sorry

end CarbonPricingTraffic
