-- Prove2me | Theorems.hex_94.hex_aa.Thm_CarbonPricingTraffic_section_1_2_heterogeneous_marginal_cost_tolls_fail
-- name    : CarbonPricingTraffic.section_1_2_heterogeneous_marginal_cost_tolls_fail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:27:34.13172+00:00
-- url     : https://prove2.me/theorems/94aac5f2-8de5-5b91-98e6-6f560d53bbfa
-- title:
--   Marginal-cost tolls fail for heterogeneous users (Pigou network)
-- statement:
--   Section 1.2 of the paper recalls that Beckmann et al. showed that marginal-cost tolls, which charge the difference between marginal social cost and marginal private cost, impose the system optimum, and that Cole et al., Fleischer et al., Karakostas–Kolliopoulos and Yang–Huang extended edge pricing to players with **heterogeneous** preferences. This theorem shows why the extension is needed: with heterogeneous toll sensitivities, marginal-cost tolls can fail, even though other tolls succeed.
--
--   **Instance (Pigou network).**
--
--   - Edge $0$ has constant travel time $1$; edge $1$ has travel time $\ell_1$, its load.
--   - Commodity $0$ has demand $1/4$ and toll sensitivity $\alpha_0=1$; commodity $1$ has demand $7/4$ and toll sensitivity $\alpha_1=2$.
--   - Path $p\in\{0,1\}$ of either commodity is edge $p$, and under tolls $\theta$ a player of commodity $i$ on edge $p$ pays $t_p(\ell_p)+\alpha_i\theta_p$.
--   - The total travel time is $T=\ell_0+\ell_1^2$.
--
--   **Theorem.**
--
--   1. Every feasible flow has $T\ge7/4$; the optimum has loads $(\ell_0,\ell_1)=(3/2,1/2)$.
--   2. Under the marginal-cost tolls $\theta=(0,\ \ell_1^*t_1'(\ell_1^*))=(0,1/2)$, every Wardrop equilibrium has loads $(7/4,1/4)$ and
--   $$
--   T=\tfrac74+\tfrac1{16}=\tfrac{29}{16}>\tfrac74 .
--   $$
--   3. Under the tolls $\theta=(0,1/4)$ there is a Wardrop equilibrium with $T=7/4$.
--
--   The marginal-cost toll is calibrated for a player who values the toll one-to-one. The toll-sensitive commodity ($\alpha_1=2$) perceives it doubled and abandons the fast edge entirely, while the insensitive commodity is too small to fill it. A smaller toll makes the sensitive commodity indifferent at the optimal load, and then the optimum is an equilibrium, in line with the [existence of optimal tolls for heterogeneous users](p2m:theorem/189bd6a0-61a7-588d-a525-3740a1d46a02).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (Beckmann et al. [5] marginal-cost tolls; heterogeneous players: Cole et al. [11], Fleischer et al. [21], Karakostas and Kolliopoulos [32], Yang and Huang [61]; Pigou [45])

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Marginal-cost tolls fail for heterogeneous users** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8: "Beckmann et al. showed
that charging the difference between marginal social costs and marginal costs imposes the
system-optimal flow", and the extension of edge pricing to players with heterogeneous preferences by
Cole et al., Fleischer et al., Karakostas and Kolliopoulos, Yang and Huang). Pigou network with
edges `0` (travel time `1`) and `1` (travel time `ℓ_1`), commodities with demands `1/4` and `7/4`
and toll sensitivities `α = (1, 2)`; path `p` of either commodity is edge `p`. The minimum total
travel time is `7/4`, attained at loads `(3/2, 1/2)`. Under the marginal-cost tolls
`θ = (0, ℓ*_1 t_1'(ℓ*_1)) = (0, 1/2)` every Wardrop equilibrium has loads `(7/4, 1/4)` and total
travel time `29/16 > 7/4`. The tolls `θ = (0, 1/4)` admit a Wardrop equilibrium with total travel
time `7/4`. -/
theorem section_1_2_heterogeneous_marginal_cost_tolls_fail :
    let N : Inst := { I := Fin 2, P := fun _ => Fin 2, d := fun i => if i = 0 then 1 / 4 else 7 / 4, d_pos := fun i => by split_ifs <;> norm_num }
    let α : N.I → ℝ := fun i => if i = 0 then 1 else 2
    let load : N.Flow → Fin 2 → ℝ := fun x e =>
      ∑ ip ∈ Finset.univ.filter (fun ip : N.Path => (ip.2 : Fin 2) = e), x ip
    let t : Fin 2 → ℝ → ℝ := fun e z => if e = 0 then 1 else z
    let cost : (Fin 2 → ℝ) → N.Flow → N.Flow := fun θ x ip =>
      t ip.2 (load x ip.2) + α ip.1 * θ ip.2
    let T : N.Flow → ℝ := fun x => ∑ e, load x e * t e (load x e)
    (∀ x ∈ N.feasible, 7 / 4 ≤ T x) ∧
      (∀ x, N.IsWardrop (cost (fun e => if e = 0 then 0 else 1 / 2)) x →
        load x 0 = 7 / 4 ∧ load x 1 = 1 / 4 ∧ T x = 29 / 16) ∧
      ∃ u, N.IsWardrop (cost (fun e => if e = 0 then 0 else 1 / 4)) u ∧ T u = 7 / 4 := by sorry

end CarbonPricingTraffic
