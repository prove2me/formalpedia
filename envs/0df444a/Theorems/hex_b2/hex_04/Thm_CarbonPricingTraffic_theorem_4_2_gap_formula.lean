-- Prove2me | Theorems.hex_b2.hex_04.Thm_CarbonPricingTraffic_theorem_4_2_gap_formula
-- name    : CarbonPricingTraffic.theorem_4_2_gap_formula
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:10:54.947855+00:00
-- url     : https://prove2.me/theorems/b2047d45-7fbd-5786-bcba-33ffc86eb8e7
-- title:
--   Closed form $D=\langle\tau(y),y\rangle-\sum_i d_i\min_p\tau_{i,p}(y)$ of the constant in Theorem 4.2
-- statement:
--   Let $c\in\mathbb R^P$ be any cost vector and $y\in\mathbb R^P$ any flow. Over the feasible set
--   $$
--   F=\Big\{x\ge0:\ \textstyle\sum_{p\in P_i}x_{i,p}=d_i\ \text{for all commodities } i\Big\},
--   $$
--   the linear function $x\mapsto\langle c,\,y-x\rangle$ attains its maximum, and
--   $$
--   \max_{x\in F}\langle c,\,y-x\rangle\;=\;\langle c,y\rangle-\sum_{i}d_i\cdot\min_{p\in P_i}c_{i,p}.
--   $$
--   The maximum is attained by routing each commodity's whole demand on a cheapest path.
--
--   With $c=\tau(y)$ this is the constant $D$ in the proof of Theorem 4.2, so the implementing prices $\lambda_j=(D+1)/((\rho-U)\alpha_jB_j)$ of Theorem 4.2 need only one shortest-path computation per commodity with respect to the travel times $\tau(y)$. The same constant appears in Theorem 3.4.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 4.2 (p. 24): D = max over F of <tau(y), y - x>, and 'prices ... can be obtained using linear optimization'

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Closed form of the constant `D` of Theorem 4.2** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 4.2, p. 24: "prices ... can
be obtained using linear optimization", with `D = max_{x ∈ F} ⟨τ(y), y − x⟩`). For every cost vector
`c ∈ ℝ^P` (e.g. `c = τ(y)`) and every `y`, the maximum of `x ↦ ⟨c, y − x⟩` over the feasible flows
is attained and equals `⟨c, y⟩ − ∑_i d_i · min_{p ∈ P_i} c_{i,p}`: the linear program reduces to one
shortest-path computation per commodity. -/
theorem theorem_4_2_gap_formula (N : Inst) (c y : N.Flow) :
    IsGreatest ((fun x => ∑ ip, c ip * (y ip - x ip)) '' N.feasible)
        (∑ ip, c ip * y ip - ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty
          (fun p : N.P i => c ⟨i, p⟩)) ∧
      sSup ((fun x => ∑ ip, c ip * (y ip - x ip)) '' N.feasible) =
        ∑ ip, c ip * y ip - ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty
          (fun p : N.P i => c ⟨i, p⟩) := by sorry

end CarbonPricingTraffic
