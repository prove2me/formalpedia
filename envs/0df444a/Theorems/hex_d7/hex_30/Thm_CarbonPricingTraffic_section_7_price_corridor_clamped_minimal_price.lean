-- Prove2me | Theorems.hex_d7.hex_30.Thm_CarbonPricingTraffic_section_7_price_corridor_clamped_minimal_price
-- name    : CarbonPricingTraffic.section_7_price_corridor_clamped_minimal_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:09:41.712234+00:00
-- url     : https://prove2.me/theorems/d730f189-a616-590f-9dff-c240e5ec3a70
-- title:
--   Single-pollutant corridor price: the minimal price clamped to the corridor
-- statement:
--   This result gives a closed form for the corridor equilibrium price of a single pollutant: a price floor and ceiling simply clamp the minimal price that implements the budget.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$), let $g\in\mathbb R^P$ be constant per-unit emission factors with total emissions $G(z)=\sum_pg_pz_p$, and let $B$ be a budget. For every price $t\ge0$ fix an equilibrium $x(t)\in\mathrm{WE}(\tau+tg)$. Let $m$ be the minimal price implementing $B$, i.e. the least $t\ge0$ such that every equilibrium at price $t$ satisfies $G\le B$. For a price corridor $0\le\ell\le h$, put
--   $$\lambda_c=\min\big(h,\ \max(\ell,\ m)\big).$$
--   Then $\ell\le\lambda_c\le h$, $x(\lambda_c)\in\mathrm{WE}(\tau+\lambda_cg)$, and:
--
--   1. if $\lambda_c>\ell$, every equilibrium $y$ at price $\lambda_c$ satisfies $G(y)\ge B$;
--   2. if $\lambda_c<h$, every equilibrium $y$ at price $\lambda_c$ satisfies $G(y)\le B$.
--
--   So $\lambda_c$ is a corridor equilibrium price. The interpretation:
--
--   - if $m$ lies inside the corridor, the corridor is irrelevant;
--   - if $m$ is below the floor, the floor price applies and the budget is undershot;
--   - if $m$ is above the ceiling, the ceiling price applies and the budget is exceeded.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Lemma 4.1 and Remark 4.1, p. 25 (monotonicity and minimal price); Lemma 5.6, p. 34 (market equilibrium prices); Section 1, p. 3 (ETS-II for road transport)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **With one pollutant, the corridor equilibrium price is the minimal market price clamped to the
corridor** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Lemma 4.1 and Remark 4.1, p. 25, monotonicity of the total externality and the
minimal price; Lemma 5.6, p. 34, market equilibrium prices; Section 1, p. 3, ETS-II). Let `τ` be
`μ`-strongly monotone on the feasible set, `g` constant emission factors, `B` a budget,
`xs t ∈ WE(τ + t g)` for `t ≥ 0`, and `m` the minimal price implementing `B`. For a price corridor
`0 ≤ lo ≤ hi`, the clamped price `λc = min(hi, max(lo, m))` is a corridor equilibrium price:
`lo ≤ λc ≤ hi`, `xs λc ∈ WE(λc)`, every equilibrium at `λc` emits at least `B` if `λc > lo`, and at
most `B` if `λc < hi`. -/
theorem section_7_price_corridor_clamped_minimal_price (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B : ℝ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) :
    let lc := min hi (max lo m)
    lo ≤ lc ∧ lc ≤ hi ∧ xs lc ∈ N.WE1 τ g lc ∧
      (lo < lc → ∀ y ∈ N.WE1 τ g lc, B ≤ N.G1 g y) ∧
      (lc < hi → ∀ y ∈ N.WE1 τ g lc, N.G1 g y ≤ B) := by sorry

end CarbonPricingTraffic
