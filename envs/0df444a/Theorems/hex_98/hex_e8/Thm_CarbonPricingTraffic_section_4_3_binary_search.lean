-- Prove2me | Theorems.hex_98.hex_e8.Thm_CarbonPricingTraffic_section_4_3_binary_search
-- name    : CarbonPricingTraffic.section_4_3_binary_search
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:44:18.115078+00:00
-- url     : https://prove2.me/theorems/98e847c1-8e03-558c-b520-7648a3d45356
-- title:
--   Binary search for the minimal price (Section 4.3)
-- statement:
--   Consider a single externality class with constant, nonnegative externality factors $g_{i,p}\ge0$, so that $G(x)=\sum_{(i,p)}g_{i,p}\,x_{i,p}$. Let the travel time function $\tau$ be continuous with a convex potential $\Phi$, and write $\mathrm{WE}(\lambda)$ for the Wardrop equilibria with respect to $c^\lambda=\tau+\lambda g$. Fix a budget $B\in\mathbb R$ and prices $0\le \mathrm{lo}\le \mathrm{hi}$ such that
--
--   1. some $x\in\mathrm{WE}(\mathrm{lo})$ violates the budget, $G(x)>B$;
--   2. some $x\in\mathrm{WE}(\mathrm{hi})$ respects it, $G(x)\le B$.
--
--   Then for every $k\in\mathbb N$ there are prices $\mathrm{lo}\le a\le b\le\mathrm{hi}$ with
--   $$
--   b-a=\frac{\mathrm{hi}-\mathrm{lo}}{2^k}
--   $$
--   such that some equilibrium at $a$ violates $B$, some equilibrium at $b$ respects $B$, every equilibrium at every price $0\le t<a$ violates $B$, and every equilibrium at every price $t>b$ respects $B$.
--
--   This is the binary search for the minimal price described after Remark 4.1: by the monotonicity of Lemma 4.1, the bracket $[a,b]$ obtained after $k$ bisection steps contains the threshold price, which is therefore located up to precision $(\mathrm{hi}-\mathrm{lo})/2^k$. The upper bound from the proof of Corollary 3.1 can serve as the initial value $\mathrm{hi}$.
--
--   **Formalization Note.** One externality class is `J = Unit` with constant factors `g0`, scalar prices, `WE1` and `G1`. Continuity of $\tau$ guarantees an equilibrium at each midpoint.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 4.3, paragraph after Remark 4.1 (binary search using Lemma 4.1 and the bound from Corollary 3.1), p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Binary search for the minimal price** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Section 4.3, paragraph after Remark 4.1, p. 25).
Assume `|J| = 1`, `τ` is continuous with a convex potential `Φ`, and all `g_{i,p}` are constant and
nonnegative. Let `0 ≤ lo ≤ hi`, let some equilibrium at price `lo` violate the budget `B`, and let
some equilibrium at price `hi` respect it. Then after `k` bisection steps there is a bracket
`[a, b] ⊆ [lo, hi]` of length `(hi - lo) / 2^k` such that every equilibrium at any price
`0 ≤ t < a` violates `B`, every equilibrium at any price `t > b` respects `B`, and both endpoints
carry the witnesses required to continue the search. -/
theorem section_4_3_binary_search (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) (B lo hi : ℝ) (hlo : 0 ≤ lo) (hlh : lo ≤ hi)
    (hxlo : ∃ x ∈ N.WE1 τ g0 lo, B < N.G1 g0 x) (hxhi : ∃ x ∈ N.WE1 τ g0 hi, N.G1 g0 x ≤ B)
    (k : ℕ) :
    ∃ a b : ℝ, lo ≤ a ∧ a ≤ b ∧ b ≤ hi ∧ b - a = (hi - lo) / 2 ^ k ∧
      (∃ x ∈ N.WE1 τ g0 a, B < N.G1 g0 x) ∧ (∃ x ∈ N.WE1 τ g0 b, N.G1 g0 x ≤ B) ∧
      (∀ t : ℝ, 0 ≤ t → t < a → ∀ x ∈ N.WE1 τ g0 t, B < N.G1 g0 x) ∧
      (∀ t : ℝ, b < t → ∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x ≤ B) := by sorry

end CarbonPricingTraffic
