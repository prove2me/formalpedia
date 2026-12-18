-- Prove2me | Theorems.hex_ab.hex_8b.Thm_CarbonPricingTraffic_section_4_3_binary_search_monotone
-- name    : CarbonPricingTraffic.section_4_3_binary_search_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:31:41.863222+00:00
-- url     : https://prove2.me/theorems/ab8b4a7a-ea80-56c9-91d2-1b75646f30a0
-- title:
--   Binary search for the minimal price under monotone travel times
-- statement:
--   Let the travel times $\tau$ be continuous and **monotone** on the set $F$ of feasible flows, $\langle\tau(x)-\tau(y),x-y\rangle\ge0$, possibly without a potential. Consider one externality class with constant factors $g^0$ and $G(x)=\sum_{(i,p)}g^0_{i,p}x_{i,p}$. Let $0\le\mathrm{lo}\le\mathrm{hi}$ be prices such that some equilibrium at $\mathrm{lo}$ violates the budget, $G(x)>B$, and some equilibrium at $\mathrm{hi}$ respects it, $G(x)\le B$. Then for every $k\in\mathbb N$ there is a bracket $[a,b]\subseteq[\mathrm{lo},\mathrm{hi}]$ with
--   $$b-a=\frac{\mathrm{hi}-\mathrm{lo}}{2^k}$$
--   such that:
--
--   1. some equilibrium at price $a$ violates $B$ and some equilibrium at price $b$ respects $B$;
--   2. every equilibrium at any price $0\le t<a$ violates $B$;
--   3. every equilibrium at any price $t>b$ respects $B$.
--
--   The minimal implementing price is therefore located to precision $(\mathrm{hi}-\mathrm{lo})/2^k$ after $k$ equilibrium computations. This is the bisection of Section 4.3, which the paper states for travel times with a convex potential; monotonicity of $\tau$ suffices.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 4.3, paragraph after Remark 4.1, p. 25 ('This monotonicity of the total externality allows a simple binary search for the minimal λ'), generalized to continuous monotone travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Binary search for the minimal price under monotone travel times** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 4.3, paragraph
after Remark 4.1, p. 25, generalized from travel times with a convex potential to continuous monotone
travel times, `⟨τ(x) − τ(y), x − y⟩ ≥ 0` on `F`). For one externality class with constant factors
`g0`, let `0 ≤ lo ≤ hi`, let some equilibrium at price `lo` violate the budget `B`, and let some
equilibrium at price `hi` respect it. Then after `k` bisection steps there is a bracket
`[a, b] ⊆ [lo, hi]` of length `(hi - lo) / 2^k` such that every equilibrium at any price
`0 ≤ t < a` violates `B`, every equilibrium at any price `t > b` respects `B`, and both endpoints
carry the witnesses required to continue the search. -/
theorem section_4_3_binary_search_monotone (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (B lo hi : ℝ) (hlo : 0 ≤ lo) (hlh : lo ≤ hi)
    (hxlo : ∃ x ∈ N.WE1 τ g0 lo, B < N.G1 g0 x) (hxhi : ∃ x ∈ N.WE1 τ g0 hi, N.G1 g0 x ≤ B)
    (k : ℕ) :
    ∃ a b : ℝ, lo ≤ a ∧ a ≤ b ∧ b ≤ hi ∧ b - a = (hi - lo) / 2 ^ k ∧
      (∃ x ∈ N.WE1 τ g0 a, B < N.G1 g0 x) ∧ (∃ x ∈ N.WE1 τ g0 b, N.G1 g0 x ≤ B) ∧
      (∀ t : ℝ, 0 ≤ t → t < a → ∀ x ∈ N.WE1 τ g0 t, B < N.G1 g0 x) ∧
      (∀ t : ℝ, b < t → ∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x ≤ B) := by sorry

end CarbonPricingTraffic
