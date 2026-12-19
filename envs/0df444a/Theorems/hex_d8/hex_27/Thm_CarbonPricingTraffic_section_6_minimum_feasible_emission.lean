-- Prove2me | Theorems.hex_d8.hex_27.Thm_CarbonPricingTraffic_section_6_minimum_feasible_emission
-- name    : CarbonPricingTraffic.section_6_minimum_feasible_emission
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:00:09.729515+00:00
-- url     : https://prove2.me/theorems/d8275539-f3d5-5684-9f66-1ba3342be20b
-- title:
--   The minimum feasible emission is $\sum_i d_i \min_p g_{i,p}$
-- statement:
--   The figures of the computational study draw a dashed line at the *minimum feasible emissions*, the smallest total emission any feasible flow can achieve. For the Berlin Center network the text notes that "the minimal feasible budget is $6.15\cdot10^5$ km" (Section 6.2, p. 36, and Figure 4). This theorem shows that, for constant externalities, this quantity is computed by one shortest-path problem per commodity. It also characterizes the flows that attain it.
--
--   **Setting.** Let $g_{i,p}$ be a constant externality for each commodity–path pair, for instance the path length $g_{i,p}=\sum_{e\in p}g_e$. The total externality of a flow $x$ is $G(x)=\sum_{(i,p)}g_{i,p}x_{i,p}$. For each commodity $i$, let
--   $$m_i=\min_{p\in\mathcal P_i}g_{i,p}$$
--   be its $g$-shortest-path value.
--
--   **Statement.**
--
--   1. Every feasible flow $x$ satisfies
--   $$G(x)\ \ge\ \sum_{i}d_i\,m_i .$$
--   2. Some feasible flow attains this value: the all-or-nothing flow that sends the whole demand $d_i$ of each commodity along one path of minimum $g$.
--   3. A feasible flow $x$ attains the minimum, $G(x)=\sum_i d_im_i$, if and only if every path it uses is a $g$-shortest path: $x_{i,p}>0$ implies $g_{i,p}=m_i$.
--
--   Hence the minimal feasible budget equals $B_{\min}=\sum_i d_i\min_p g_{i,p}$, and with emission factors equal to edge lengths it is the demand-weighted sum of shortest-path distances. This is the lower limit of the emission curves. Feasible budgets $B$ are exactly those with $B\ge B_{\min}$, and the high-price limits of the emission curve approach this value.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.2, p. 36 ("the minimal feasible budget is 6.15e5 km") and Figure 4 caption ("The dashed line indicates the minimum feasible emissions"); Definition 2.2.1 (feasible budgets), p. 9

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The minimum feasible emission is a shortest-path quantity** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.2, p. 36 and Figure 4: "the
minimal feasible budget is 6.15 · 10^5 km"; "The dashed line indicates the minimum feasible
emissions"). For a constant externality `g` (e.g. path lengths `g_{i,p} = ∑_{e ∈ p} g_e`), the
minimum total externality over all feasible flows equals `∑_i d_i · min_{p ∈ P_i} g_{i,p}`:
1. every feasible flow `x` has `G(x) ≥ ∑_i d_i min_p g_{i,p}`;
2. there is a feasible (all-or-nothing) flow attaining it, which sends each commodity's demand along a
   single path of minimum `g`;
3. a feasible flow attains the minimum iff it uses only `g`-shortest paths. -/
theorem section_6_minimum_feasible_emission (N : Inst) (g0 : N.Path → ℝ) :
    let m : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => g0 ⟨i, p⟩)
    (∀ x ∈ N.feasible, ∑ i, N.d i * m i ≤ N.G1 g0 x) ∧
    (∃ x ∈ N.feasible, N.G1 g0 x = ∑ i, N.d i * m i) ∧
    ∀ x ∈ N.feasible, (N.G1 g0 x = ∑ i, N.d i * m i ↔ ∀ ip, 0 < x ip → g0 ip = m ip.1) := by sorry

end CarbonPricingTraffic
