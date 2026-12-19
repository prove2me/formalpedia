-- Prove2me | Theorems.hex_a5.hex_25.Thm_CarbonPricingTraffic_section_7_equilibrium_cost_demand_monotone
-- name    : CarbonPricingTraffic.section_7_equilibrium_cost_demand_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:25:32.24273+00:00
-- url     : https://prove2.me/theorems/a52594d7-15c8-5d09-a094-e3f11d2d404d
-- title:
--   Equilibrium generalized costs rise with demand under any monotone priced cost
-- statement:
--   The computational study of the paper holds travel demand fixed, and Section 7 points to elastic demand and robustness to uncertain parameters as next steps. This theorem gives a comparative-statics fact valid in every network, without path-separability. Under any monotone generalized cost, including the priced cost $\tau+\lambda g$ under a carbon price, the equilibrium cost of travel cannot fall when demand rises.
--
--   Consider a routing game with commodities $i$, path sets $\mathcal P_i$ and a cost map $c$ assigning to each flow $z$ and path $p$ a cost $c_p(z)$. Assume $c$ is monotone on nonnegative flows:
--
--   $$
--   \sum_p\bigl(c_p(z)-c_p(w)\bigr)(z_p-w_p)\ge0 .
--   $$
--
--   Let $x$ be a Wardrop equilibrium for demands $d$ and $y$ one for demands $d'$ (both positive). For an equilibrium $z$, let $\pi_i(z)=\min_{p\in\mathcal P_i}c_p(z)$ be the equilibrium cost of commodity $i$. Then
--
--   $$
--   \sum_i\bigl(\pi_i(y)-\pi_i(x)\bigr)\bigl(d'_i-d_i\bigr)\ \ge\ 0 .
--   $$
--
--   In particular, if only the demand of a single commodity $i_0$ grows ($d'_i=d_i$ for $i\neq i_0$ and $d_{i_0}<d'_{i_0}$), then its equilibrium cost does not fall:
--
--   $$
--   \pi_{i_0}(x)\le\pi_{i_0}(y).
--   $$
--
--   Unlike path flows and total emissions, which can move against demand in networks such as Braess' (`section_7_robust_demand_braess`, `section_7_demand_emission_paradox`), the equilibrium generalized cost always responds to demand in the expected direction.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: fixed travel demand, elastic demand, robustness to uncertain parameters; Definition 2.1 (p. 9) and Lemma 3.1 (p. 10)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Equilibrium travel costs rise with demand for every monotone (priced) cost** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7,
p. 40: the study "holds travel demand fixed", elastic demand and robustness to uncertain
parameters; Definition 2.1, p. 9, and the variational inequality of Lemma 3.1, p. 10). Let the
cost `c` (for instance the priced cost `τ + λ g` with monotone `τ` and constant `g`) be monotone
on nonnegative flows, let `x` be a Wardrop equilibrium for the demands `d = N.d` and `y` one for
demands `d'`, and let `π_i(x) = min_p c_{i,p}(x)` be the equilibrium cost of commodity `i`. Then
`∑_i (π_i(y) − π_i(x)) (d'_i − d_i) ≥ 0`. In particular, if only the demand of commodity `i₀`
grows (`d'_i = d_i` for `i ≠ i₀`, `d_{i₀} < d'_{i₀}`), its equilibrium cost does not fall:
`π_{i₀}(x) ≤ π_{i₀}(y)`. -/
theorem section_7_equilibrium_cost_demand_monotone (N : Inst) (c : N.Flow → N.Flow)
    (hmon : ∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) →
      0 ≤ ∑ ip, (c x ip - c y ip) * (x ip - y ip))
    (d' : N.I → ℝ) (hd' : ∀ i, 0 < d' i) :
    let N' : Inst := { N with d := d', d_pos := hd' }
    let π : N.Flow → N.I → ℝ := fun z i => Finset.univ.inf' Finset.univ_nonempty
      (fun p : N.P i => c z ⟨i, p⟩)
    ∀ x y : N.Flow, N.IsWardrop c x → N'.IsWardrop c y →
      0 ≤ ∑ i, (π y i - π x i) * (d' i - N.d i) ∧
      ∀ i₀ : N.I, (∀ i, i ≠ i₀ → d' i = N.d i) → N.d i₀ < d' i₀ → π x i₀ ≤ π y i₀ := by sorry

end CarbonPricingTraffic
