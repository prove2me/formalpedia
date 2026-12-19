-- Prove2me | Theorems.hex_9f.hex_ce.Thm_CarbonPricingTraffic_section_6_2_double_dividend
-- name    : CarbonPricingTraffic.section_6_2_double_dividend
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:52:39.776247+00:00
-- url     : https://prove2.me/theorems/9fce8ec5-bd6b-5631-9a71-afa47e22a442
-- title:
--   Double dividend: a carbon price can lower both emissions and total travel time
-- statement:
--   A single commodity with demand $1$ chooses between two parallel roads:
--
--   1. a **congestible polluting** road with travel time $z$ at load $z$ and emission factor $1$;
--   2. a **clean** road with constant travel time $1$ and emission factor $0$.
--
--   Let $G(x)=x_1$ be the total emission and $T(x)=\sum_p\tau_p(x)x_p$ the total travel time. Then:
--
--   1. for every carbon price $t\in[0,1]$, Wardrop equilibria exist, and every equilibrium $x\in\mathrm{WE}(t)$ has
--   $$x_1=1-t,\qquad G(x)=1-t,\qquad T(x)=1-t+t^2;$$
--   2. for every $t\in(0,1)$, every equilibrium at price $t$ has strictly smaller emission **and** strictly smaller total travel time than every equilibrium at price $0$;
--   3. at $t=\tfrac12$, every equilibrium minimizes the total travel time over all feasible flows, with $T=\tfrac34$.
--
--   Without pricing, drivers overuse the polluting road, a Pigou-type inefficiency. A carbon price then acts also as a congestion toll and yields a **double dividend**. This explains the observation of Section 6.2 for the Anaheim network, where the total travel time decreases at low prices and stays below its zero-price value for a range of prices.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.2, p. 37 (Anaheim: total travel time decreases at low prices and remains below the zero-price travel time)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Double dividend: a carbon price can reduce both emissions and total travel time**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 6.2, p. 37: "In this network [Anaheim], the total travel time decreases at low prices and
remains below the zero-price travel time until the price reaches 3.8 min/km"). One commodity with
demand `1` chooses between a congestible polluting road (travel time `z` at load `z`, emission `1`)
and a clean road of constant travel time `1` (emission `0`). For every carbon price `t ∈ [0, 1]`,
Wardrop equilibria exist and every equilibrium `x ∈ WE(t)` sends `1 − t` on the polluting road, with
total emission `G(x) = 1 − t` and total travel time `T(x) = 1 − t + t²`. In particular every
equilibrium at a price `t ∈ (0, 1)` has strictly smaller emission and strictly smaller total travel
time than every equilibrium at price `0`; at `t = 1/2` the total travel time is the system optimum
`3/4`. -/
theorem section_6_2_double_dividend :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then x ⟨(), 0⟩ else 1
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let T : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → (N.WE1 τ g0 t).Nonempty ∧ ∀ x ∈ N.WE1 τ g0 t,
      x ⟨(), 0⟩ = 1 - t ∧ N.G1 g0 x = 1 - t ∧ T x = 1 - t + t ^ 2) ∧
    (∀ t : ℝ, 0 < t → t < 1 → ∀ x ∈ N.WE1 τ g0 t, ∀ x₀ ∈ N.WE1 τ g0 0,
      N.G1 g0 x < N.G1 g0 x₀ ∧ T x < T x₀) ∧
    (∀ x ∈ N.WE1 τ g0 (1 / 2), ∀ y ∈ N.feasible, T x ≤ T y) := by sorry

end CarbonPricingTraffic
