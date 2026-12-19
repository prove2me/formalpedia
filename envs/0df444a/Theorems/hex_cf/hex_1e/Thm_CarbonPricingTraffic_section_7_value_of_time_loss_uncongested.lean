-- Prove2me | Theorems.hex_cf.hex_1e.Thm_CarbonPricingTraffic_section_7_value_of_time_loss_uncongested
-- name    : CarbonPricingTraffic.section_7_value_of_time_loss_uncongested
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:54:54.78551+00:00
-- url     : https://prove2.me/theorems/cf1e4633-b421-527f-bbab-e918ae301b86
-- title:
--   Loss from a carbon price across values of time (uncongested): money vs. time-equivalent ranking
-- statement:
--   This result measures who loses from a carbon price when travellers differ in their value of time and congestion is absent, so travel times do not depend on the flow. It continues the source's model of "heterogeneous populations of traffic participants who evaluate the trade-off between the time costs and the monetary costs differently" (Section 1) and its call to study distributional effects of pricing (Section 7).
--
--   **Setting.**
--
--   - Commodities $i \in I$ share a common finite set $R$ of routes.
--   - Route $r$ has a fixed travel time $T_r$ and emission $e_r \ge 0$.
--   - Commodity $i$ has value of time $\alpha_i > 0$, so its generalized cost of route $r$ under carbon price $\lambda$ is $T_r + \lambda e_r/\alpha_i$.
--
--   Let $\lambda \ge 0$, let $x$ be a Wardrop equilibrium at price $\lambda$, and let $y$ be one at price $0$. Suppose commodity $i$ uses route $r$ in $x$ and route $r_0$ in $y$. Its **money-metric loss** from the price is
--
--   $$
--   L_i = (\alpha_i T_r + \lambda e_r) - \alpha_i T_{r_0},
--   $$
--
--   and its **time-equivalent loss** is $L_i/\alpha_i$. For a second commodity $k$ using $s$ in $x$ and $s_0$ in $y$, $L_k$ is defined the same way.
--
--   **Claim.**
--
--   1. The loss is nonnegative and at most the charge on the route chosen without pricing:
--   $$
--   0 \le L_i \le \lambda e_{r_0}.
--   $$
--   2. If $\alpha_k \le \alpha_i$, then $L_k \le L_i$: travellers with a higher value of time lose more money.
--   3. If $\alpha_k \le \alpha_i$, then
--   $$
--   \frac{L_i}{\alpha_i} \le \frac{L_k}{\alpha_k}:
--   $$
--   travellers with a lower value of time lose more in time-equivalent terms.
--
--   The ranking of the burden by value of time therefore depends on the unit of account. In money, high-value-of-time travellers lose more, because switching away from a charged route costs them more travel time, which they value highly. In time, low-value-of-time travellers lose more. Part 1 bounds the loss by the charge paid if behaviour did not change.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1 (p. 4, heterogeneous populations evaluating time vs. money differently) and Section 7 (p. 40, distributional effects of pricing)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Welfare loss from a carbon price across values of time, uncongested benchmark**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 1, p. 4: commodities with the same origin and destination model
"heterogeneous populations of traffic participants who evaluate the trade-off between the time
costs and the monetary costs differently"; Section 7, p. 40, distributional effects of pricing).
Commodities share a common set `R` of routes with flow-independent travel times `T_r` and
emissions `e_r ≥ 0`; commodity `i` has value of time `α_i > 0`, so its generalized cost of route
`r` at carbon price `λ` is `T_r + λ e_r / α_i`. Let `λ ≥ 0`, let `x` be a Wardrop equilibrium at
price `λ` and `y` one at price `0`. For a commodity `i` using route `r` in `x` and route `r₀` in
`y`, its money-metric loss from the price is `L_i = (α_i T_r + λ e_r) − α_i T_{r₀}` and its
time-equivalent loss is `L_i / α_i`. Then
1. `0 ≤ L_i ≤ λ e_{r₀}`: the loss is at most the charge on the route chosen without pricing;
2. if `α_k ≤ α_i`, then `L_k ≤ L_i`: travellers with a higher value of time lose more money;
3. if `α_k ≤ α_i`, then `L_i / α_i ≤ L_k / α_k`: travellers with a lower value of time lose more
   time-equivalent welfare. -/
theorem section_7_value_of_time_loss_uncongested {I R : Type} [Fintype I] [Fintype R]
    [Nonempty R] (d : I → ℝ) (hd : ∀ i, 0 < d i) (α : I → ℝ) (hα : ∀ i, 0 < α i)
    (T e : R → ℝ) (he : ∀ r, 0 ≤ e r) :
    let N : Inst := { I := I, P := fun _ => R, d := d, d_pos := hd }
    ∀ lam : ℝ, 0 ≤ lam →
      ∀ x ∈ N.WE1 (fun _ ip => T ip.2) (fun ip => e ip.2 / α ip.1) lam,
      ∀ y ∈ N.WE1 (fun _ ip => T ip.2) (fun ip => e ip.2 / α ip.1) 0,
      ∀ i k : I, ∀ r r₀ s s₀ : R, 0 < x ⟨i, r⟩ → 0 < y ⟨i, r₀⟩ → 0 < x ⟨k, s⟩ →
        0 < y ⟨k, s₀⟩ →
        (0 ≤ (α i * T r + lam * e r) - α i * T r₀ ∧
          (α i * T r + lam * e r) - α i * T r₀ ≤ lam * e r₀) ∧
        (α k ≤ α i →
          (α k * T s + lam * e s) - α k * T s₀ ≤ (α i * T r + lam * e r) - α i * T r₀ ∧
          ((α i * T r + lam * e r) - α i * T r₀) / α i ≤
            ((α k * T s + lam * e s) - α k * T s₀) / α k) := by sorry

end CarbonPricingTraffic
