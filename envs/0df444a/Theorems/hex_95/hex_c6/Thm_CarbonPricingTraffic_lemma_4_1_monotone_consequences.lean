-- Prove2me | Theorems.hex_95.hex_c6.Thm_CarbonPricingTraffic_lemma_4_1_monotone_consequences
-- name    : CarbonPricingTraffic.lemma_4_1_monotone_consequences
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:28:57.687521+00:00
-- url     : https://prove2.me/theorems/95c6ab58-7185-51e0-a0ea-b20993889f33
-- title:
--   Larger prices keep the budget; ambiguous prices are countable (monotone travel times)
-- statement:
--   Let the travel times $\tau$ be continuous and **monotone** on the set $F$ of feasible flows,
--   $$\langle\tau(x)-\tau(y),x-y\rangle\ge0\qquad(x,y\in F),$$
--   possibly asymmetric and without a potential. Consider a single externality class with constant factors $g^0$ and total externality $G(x)=\sum_{(i,p)}g^0_{i,p}x_{i,p}$. Then:
--
--   1. **Larger prices keep the budget.** If some $x_0\in\mathrm{WE}(t_0)$ with $t_0\ge0$ satisfies $G(x_0)\le B$ for a budget $B\ge0$, then for every price $t>t_0$ the set $\mathrm{WE}(t)$ is nonempty and every $x\in\mathrm{WE}(t)$ satisfies $G(x)\le B$. In particular $B$ is strictly implementable.
--   2. **Ambiguity is rare.** The set of prices $t$ at which two Wardrop equilibria $x,y\in\mathrm{WE}(t)$ have different total externality, $G(x)\neq G(y)$, is countable.
--
--   Example 4.2 shows that equilibria at a single price may have different total externalities. Part 2 shows this can only happen at countably many prices. Part 1 is the property behind the binary search of Section 4.3: once a price implements $B$, every larger price strictly implements it. Both previously required a convex potential for $\tau$; only monotonicity is needed.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Example 4.2, Lemma 4.1 and the following binary-search discussion, p. 25, generalized from convex potentials to continuous monotone travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Consequences of Lemma 4.1 for monotone travel times: larger prices keep the budget, and
ambiguous prices are countable** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Lemma 4.1 and the discussion after Example 4.2 and Remark 4.1,
p. 25, generalized from travel times with a convex potential to continuous monotone travel times).
Let `τ` be continuous and monotone on `F` (`⟨τ(x) − τ(y), x − y⟩ ≥ 0`) and let the single
externality class have constant factors `g0`. Then:
1. if some `x₀ ∈ WE(t₀)`, `t₀ ≥ 0`, respects a budget `B ≥ 0`, then for every larger price `t > t₀`
   the set `WE(t)` is nonempty and every `x ∈ WE(t)` respects `B`; in particular `B` is strictly
   implementable;
2. the set of prices `t` at which two Wardrop equilibria have different total externality is
   countable. -/
theorem lemma_4_1_monotone_consequences (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) :
    (∀ B : ℝ, 0 ≤ B → ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ ∈ N.WE1 τ g0 t₀, N.G1 g0 x₀ ≤ B → ∀ t : ℝ, t₀ < t →
      (N.WE1 τ g0 t).Nonempty ∧ (∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x ≤ B) ∧
        N.StrictlyImplementable τ (N.single g0) (fun _ => B)) ∧
    Set.Countable {t : ℝ | ∃ x ∈ N.WE1 τ g0 t, ∃ y ∈ N.WE1 τ g0 t, N.G1 g0 x ≠ N.G1 g0 y} := by sorry

end CarbonPricingTraffic
