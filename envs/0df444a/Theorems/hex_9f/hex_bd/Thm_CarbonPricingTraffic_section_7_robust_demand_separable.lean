-- Prove2me | Theorems.hex_9f.hex_bd.Thm_CarbonPricingTraffic_section_7_robust_demand_separable
-- name    : CarbonPricingTraffic.section_7_robust_demand_separable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:19:58.799274+00:00
-- url     : https://prove2.me/theorems/9fbde8ea-e26b-5766-9cf7-bdf65b8e8279
-- title:
--   Robust carbon pricing under demand uncertainty in path-separable networks
-- statement:
--   Section 7 of the paper notes that the computational study "holds travel demand fixed". It also asks for pricing rules that are robust to uncertain parameters. This theorem shows that for path-separable travel times (for example, a network of parallel routes for each commodity), demand uncertainty is easy to handle. Equilibrium path flows, and hence total emissions, are monotone in demand, so a carbon price only needs to be certified at the largest plausible demand.
--
--   Consider commodities $i$ with path sets $\mathcal P_i$. Every path $p$ has its own travel-time function $t_p(x_p)$, which depends only on the flow on that path and is strictly increasing on $[0,\infty)$. The emission factors $g^0_p$ are constant, and the price $\lambda$ is fixed. Compare two demand vectors $d\le d'$ (componentwise, both positive). Write $\mathrm{WE}_d(\lambda)$ for the Wardrop equilibria with respect to $t_p(x_p)+\lambda g^0_p$ at demands $d$, and $G(x)=\sum_p g^0_p x_p$.
--
--   1. **Monotone path flows.** For all $x\in\mathrm{WE}_d(\lambda)$, $y\in\mathrm{WE}_{d'}(\lambda)$ and every path $p$,
--
--   $$
--   x_p\le y_p .
--   $$
--
--   2. **Monotone emissions.** If $g^0\ge0$, then $G(x)\le G(y)$ for all such $x$ and $y$.
--
--   3. **Robust certificate.** If $g^0\ge0$, $\mathrm{WE}_{d'}(\lambda)$ is nonempty, and every $y\in\mathrm{WE}_{d'}(\lambda)$ satisfies $G(y)\le B$, then every $x\in\mathrm{WE}_d(\lambda)$ satisfies $G(x)\le B$.
--
--   So, in such networks, a price that keeps every equilibrium within the emission budget at the peak demand does so at every lower demand.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: fixed travel demand in the study, robustness to uncertain parameters; Definition 2.1 (p. 9)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Robust carbon pricing under demand uncertainty in path-separable networks** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7,
p. 40: the computational study "holds travel demand fixed", and pricing rules should be robust to
uncertain parameters; Definition 2.1, p. 9). Let every path have its own travel-time function
`t_p(x_p)`, strictly increasing on `[0, ∞)` (e.g. a network of parallel routes per commodity),
let the externality factors `g0` be constant and fix a price `λ`. Compare the demands `d = N.d`
with larger demands `d' ≥ d`. Then
1. every equilibrium path flow is monotone in the demand: `x_p ≤ y_p` for all `x ∈ WE_d(λ)`,
   `y ∈ WE_{d'}(λ)`;
2. if `g0 ≥ 0`, the total externality is monotone in the demand: `G(x) ≤ G(y)`;
3. (robust certificate) if `g0 ≥ 0`, `WE_{d'}(λ)` is nonempty and all its flows respect a budget
   `B`, then every equilibrium at the smaller demand `d` respects `B` as well. -/
theorem section_7_robust_demand_separable (N : Inst) (t : N.Path → ℝ → ℝ)
    (ht : ∀ ip, StrictMonoOn (t ip) (Set.Ici 0)) (g0 : N.Path → ℝ) (lam : ℝ)
    (d' : N.I → ℝ) (hd' : ∀ i, 0 < d' i) (hdd : ∀ i, N.d i ≤ d' i) :
    let N' : Inst := { N with d := d', d_pos := hd' }
    let τ : N.Flow → N.Flow := fun x ip => t ip (x ip)
    (∀ x ∈ N.WE1 τ g0 lam, ∀ y ∈ N'.WE1 τ g0 lam, ∀ ip, x ip ≤ y ip) ∧
    ((∀ ip, 0 ≤ g0 ip) → ∀ x ∈ N.WE1 τ g0 lam, ∀ y ∈ N'.WE1 τ g0 lam,
      N.G1 g0 x ≤ N'.G1 g0 y) ∧
    ((∀ ip, 0 ≤ g0 ip) → ∀ B : ℝ, (N'.WE1 τ g0 lam).Nonempty →
      (∀ y ∈ N'.WE1 τ g0 lam, N'.G1 g0 y ≤ B) → ∀ x ∈ N.WE1 τ g0 lam, N.G1 g0 x ≤ B) := by sorry

end CarbonPricingTraffic
