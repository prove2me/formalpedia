-- Prove2me | Theorems.hex_c4.hex_40.Thm_CarbonPricingTraffic_section_1_1_optimal_price_exists
-- name    : CarbonPricingTraffic.section_1_1_optimal_price_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:25:13.819372+00:00
-- url     : https://prove2.me/theorems/c440ae37-7fca-5d0b-b373-09220d6853c3
-- title:
--   Optimal carbon price exists for any continuous travel-time/emission objective
-- statement:
--   Section 1.1 notes that the total externality is unique for each fixed price. This makes it possible to optimize objectives combining travel time and emissions, such as a weighted sum, over the set of prices. This theorem shows that such an optimization always has a solution on any bounded price range.
--
--   Consider a network with edge set $E$ in which each path $p$ uses a set of edges. Edge travel times $t_e$ are **continuous and strictly increasing** in the edge load, and edges carry constant emission factors $g_e$. The path travel time is $\tau_p(x)=\sum_{e\in p}t_e(x_e)$, the path emission factor is $g_p=\sum_{e\in p}g_e$, and
--   $$T(x)=\sum_p\tau_p(x)\,x_p,\qquad G(x)=\sum_pg_p\,x_p$$
--   are the total travel time and total emission.
--
--   Let $F:\mathbb R^2\to\mathbb R$ be any continuous objective. A typical example is $F(T,G)=T+w\,G$ with a weight $w$ (a social cost of carbon). Then for every price cap $\Lambda\ge0$ there is a price $\lambda^*\in[0,\Lambda]$ such that
--
--   1. Wardrop equilibria at price $\lambda^*$ exist, and
--   2. for every equilibrium $x^*\in\mathrm{WE}(\lambda^*)$, every price $\lambda\in[0,\Lambda]$ and every equilibrium $x\in\mathrm{WE}(\lambda)$,
--   $$F\bigl(T(x^*),G(x^*)\bigr)\le F\bigl(T(x),G(x)\bigr).$$
--
--   The optimal price is well defined although equilibria need not be unique: total travel time and total emission are the same for all equilibria at a given price, and they depend continuously on the price.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.1, p. 7 (optimizing a weighted sum of travel times and the externality over all prices); Section 6.2, p. 36

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **An optimal price exists for every continuous objective in travel time and emission**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 1.1, p. 7: "Given the uniqueness of the total externality for a fixed λ, this algorithm
allows optimizing more intricate objective functions, such as a weighted sum of travel times and the
externality, over the set of all prices λ"). Consider separable, continuous, strictly increasing edge
travel times `t_e` and constant edge emissions `g_e`, and an arbitrary continuous objective
`F(T, G)` of the total travel time `T` and the total emission `G` (e.g. `F(T, G) = T + w · G`). For
every price cap `Λ ≥ 0` there is a price `λ* ∈ [0, Λ]` at which Wardrop equilibria exist, and every
equilibrium at `λ*` is at least as good for `F` as every equilibrium at every price `λ ∈ [0, Λ]`. -/
theorem section_1_1_optimal_price_exists (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t : E → ℝ → ℝ)
    (hcont : ∀ e, Continuous (t e)) (hmono : ∀ e, StrictMono (t e)) (ge : E → ℝ)
    (F : ℝ → ℝ → ℝ) (hF : Continuous fun q : ℝ × ℝ => F q.1 q.2) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let g0 : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e
    let T : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    ∃ l₀ ∈ Set.Icc 0 Λ, (N.WE1 τ g0 l₀).Nonempty ∧
      ∀ x₀ ∈ N.WE1 τ g0 l₀, ∀ l ∈ Set.Icc 0 Λ, ∀ x ∈ N.WE1 τ g0 l,
        F (T x₀) (N.G1 g0 x₀) ≤ F (T x) (N.G1 g0 x) := by sorry

end CarbonPricingTraffic
