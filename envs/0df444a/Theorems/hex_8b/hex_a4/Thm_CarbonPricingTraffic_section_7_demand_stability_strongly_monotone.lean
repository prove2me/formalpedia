-- Prove2me | Theorems.hex_8b.hex_a4.Thm_CarbonPricingTraffic_section_7_demand_stability_strongly_monotone
-- name    : CarbonPricingTraffic.section_7_demand_stability_strongly_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:34:18.156284+00:00
-- url     : https://prove2.me/theorems/8ba449b8-ac88-5af3-8794-17c72a0d3487
-- title:
--   Strongly monotone priced costs: equilibrium flows and emissions are stable under demand changes
-- statement:
--   Section 7 of the paper notes that the computational study holds travel demand fixed and asks for pricing rules that are robust to uncertain parameters. In general networks, equilibrium emissions need not be monotone in demand (`section_7_demand_emission_paradox`). This theorem gives a quantitative substitute: when the priced cost is strongly monotone, emissions can change only as much as the induced change in equilibrium costs allows.
--
--   Consider a routing game with commodities $i$, path sets $\mathcal P_i$ and a cost map $c$ that is $\mu$-strongly monotone on nonnegative flows ($\mu>0$):
--
--   $$
--   \mu\sum_p(x_p-y_p)^2\le\sum_p\bigl(c_p(x)-c_p(y)\bigr)(x_p-y_p).
--   $$
--
--   For example, $c=\tau+\lambda g$ with $\tau$ strongly monotone and $g$ constant. Let $x$ be a Wardrop equilibrium for demands $d$ and $y$ one for demands $d'$ (both positive), and let $\pi_i(z)=\min_{p\in\mathcal P_i}c_p(z)$. Write $\Delta=\sum_i(\pi_i(y)-\pi_i(x))(d'_i-d_i)$.
--
--   1. **Flow stability:**
--
--   $$
--   \mu\sum_p(x_p-y_p)^2\le\Delta .
--   $$
--
--   2. **Emission stability:** for every externality vector $g$, with $G(z)=\sum_pg_pz_p$,
--
--   $$
--   \mu\,\bigl(G(x)-G(y)\bigr)^2\le\Bigl(\sum_pg_p^2\Bigr)\,\Delta .
--   $$
--
--   3. **Uniqueness:** if $d'=d$, then $x=y$.
--
--   Combined with bounds on the equilibrium costs, this turns demand uncertainty into an explicit error bar on the emissions of any carbon-price equilibrium.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: fixed travel demand, robustness to uncertain parameters; Definition 2.1 (p. 9), Lemma 3.1 (p. 10)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Quantitative demand robustness for strongly monotone (priced) costs** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7,
p. 40: the study "holds travel demand fixed", and pricing rules should be robust to uncertain
parameters; Definition 2.1, p. 9, and Lemma 3.1, p. 10). Let the cost `c` be `μ`-strongly
monotone on nonnegative flows, `μ ∑ (x − y)² ≤ ⟨c(x) − c(y), x − y⟩`, let `x` be a Wardrop
equilibrium for the demands `d = N.d` and `y` one for demands `d'`, and let
`π_i(z) = min_p c_{i,p}(z)`. Then
1. `μ ∑_p (x_p − y_p)² ≤ ∑_i (π_i(y) − π_i(x)) (d'_i − d_i)`;
2. for every externality vector `g`, the total externalities satisfy
   `μ (G(x) − G(y))² ≤ (∑_p g_p²) · ∑_i (π_i(y) − π_i(x)) (d'_i − d_i)`;
3. if the demands coincide, the equilibria coincide: `x = y`. -/
theorem section_7_demand_stability_strongly_monotone (N : Inst) (c : N.Flow → N.Flow)
    (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) →
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (c x ip - c y ip) * (x ip - y ip))
    (d' : N.I → ℝ) (hd' : ∀ i, 0 < d' i) (g0 : N.Path → ℝ) :
    let N' : Inst := { N with d := d', d_pos := hd' }
    let π : N.Flow → N.I → ℝ := fun z i => Finset.univ.inf' Finset.univ_nonempty
      (fun p : N.P i => c z ⟨i, p⟩)
    ∀ x y : N.Flow, N.IsWardrop c x → N'.IsWardrop c y →
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ i, (π y i - π x i) * (d' i - N.d i) ∧
      μ * (N.G1 g0 x - N'.G1 g0 y) ^ 2 ≤
        (∑ ip, g0 ip ^ 2) * ∑ i, (π y i - π x i) * (d' i - N.d i) ∧
      ((∀ i, d' i = N.d i) → x = y) := by sorry

end CarbonPricingTraffic
