-- Prove2me | Theorems.hex_b5.hex_0c.Thm_CarbonPricingTraffic_section_7_value_of_time_incidence
-- name    : CarbonPricingTraffic.section_7_value_of_time_incidence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:43:36.058217+00:00
-- url     : https://prove2.me/theorems/b50cd5e5-6355-5904-820d-ce207048b4fe
-- title:
--   Incidence of a carbon price across values of time: time burden vs. money burden
-- statement:
--   This result compares how a carbon price burdens travellers who value time differently. The source models such travellers as commodities with the same origin and destination: "heterogeneous populations of traffic participants who evaluate the trade-off between the time costs and the monetary costs differently" (Section 1). It is a contribution to the distributional questions raised in Section 7.
--
--   **Setting.**
--
--   - Commodities $i \in I$ have demands $d_i > 0$ and share a common finite set $R$ of routes.
--   - Route $r$ has travel time $T_r(x)$, which may depend on the whole flow $x$, and emission $e_r \ge 0$.
--   - Commodity $i$ has value of time $\alpha_i > 0$.
--   - Under a carbon price $\lambda \ge 0$, the generalized cost of route $r$ for commodity $i$ is $T_r(x) + \lambda e_r/\alpha_i$ in time units, and $\alpha_i T_r(x) + \lambda e_r$ in money units.
--
--   **Claim.** Let $x$ be a Wardrop equilibrium of these costs with nonnegative travel times. Let $\alpha_k < \alpha_i$, let $r$ be a route used by commodity $i$, and let $s$ be a route used by commodity $k$. Then:
--
--   1. **Time units.** The low-value-of-time commodity has the larger equilibrium cost:
--   $$
--   T_r(x) + \frac{\lambda e_r}{\alpha_i} \;\le\; T_s(x) + \frac{\lambda e_s}{\alpha_k}.
--   $$
--   2. **Money units.** The order reverses:
--   $$
--   \alpha_k T_s(x) + \lambda e_s \;\le\; \alpha_i T_r(x) + \lambda e_r.
--   $$
--   3. **Envelope bounds.** The gap in money cost is the value-of-time gap times a travel time, bracketed by the two commodities' routes:
--   $$
--   (\alpha_i - \alpha_k)\, T_r(x) \;\le\; \bigl(\alpha_i T_r(x) + \lambda e_r\bigr) - \bigl(\alpha_k T_s(x) + \lambda e_s\bigr) \;\le\; (\alpha_i - \alpha_k)\, T_s(x).
--   $$
--
--   The claim describes the incidence of a uniform carbon price on heterogeneous travellers at a common equilibrium. Travellers with a low value of time give up the most in time-equivalent terms, since they switch to slower, cleaner routes. Travellers with a high value of time pay more in money. Part 3 is a discrete envelope theorem: the equilibrium money cost behaves like a concave function of the value of time, whose slope lies between the travel times of the routes used.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1 (p. 4, heterogeneous populations evaluating time vs. money differently) and Section 7 (p. 40, distributional effects of pricing)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Incidence of a carbon price across values of time** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4: commodities with
the same origin and destination model "heterogeneous populations of traffic participants who
evaluate the trade-off between the time costs and the monetary costs differently"; Section 7,
p. 40, distributional effects of pricing). Commodities `i` share a common set `R` of routes with
common travel times `T_r(x)` and emissions `e_r ≥ 0`; commodity `i` has value of time `α_i > 0`,
so its generalized cost of route `r` in time units is `T_r(x) + λ e_r / α_i` and in money units
`α_i T_r(x) + λ e_r`. At a carbon price `λ ≥ 0`, in every Wardrop equilibrium `x` with nonnegative
travel times, let `α_k < α_i`, let `r` be a route used by `i` and `s` a route used by `k`. Then
1. (time units) `T_r(x) + λ e_r / α_i ≤ T_s(x) + λ e_s / α_k`: the low-value-of-time commodity bears
   the larger generalized cost in time units;
2. (money units) `α_k T_s(x) + λ e_s ≤ α_i T_r(x) + λ e_r`: it bears the smaller cost in money;
3. (envelope bounds) the difference of the money costs lies between the value-of-time gap times
   the two travel times:
   `(α_i − α_k) T_r(x) ≤ (α_i T_r(x) + λ e_r) − (α_k T_s(x) + λ e_s) ≤ (α_i − α_k) T_s(x)`. -/
theorem section_7_value_of_time_incidence {I R : Type} [Fintype I] [Fintype R] [Nonempty R]
    (d : I → ℝ) (hd : ∀ i, 0 < d i) (α : I → ℝ) (hα : ∀ i, 0 < α i) (e : R → ℝ)
    (he : ∀ r, 0 ≤ e r) :
    let N : Inst := { I := I, P := fun _ => R, d := d, d_pos := hd }
    ∀ (T : N.Flow → R → ℝ) (lam : ℝ), 0 ≤ lam →
      ∀ x ∈ N.WE1 (fun x ip => T x ip.2) (fun ip => e ip.2 / α ip.1) lam,
      (∀ r, 0 ≤ T x r) →
      ∀ i k : I, α k < α i → ∀ r s : R, 0 < x ⟨i, r⟩ → 0 < x ⟨k, s⟩ →
        T x r + lam * e r / α i ≤ T x s + lam * e s / α k ∧
        α k * T x s + lam * e s ≤ α i * T x r + lam * e r ∧
        (α i - α k) * T x r ≤ (α i * T x r + lam * e r) - (α k * T x s + lam * e s) ∧
        (α i * T x r + lam * e r) - (α k * T x s + lam * e s) ≤ (α i - α k) * T x s := by sorry

end CarbonPricingTraffic
