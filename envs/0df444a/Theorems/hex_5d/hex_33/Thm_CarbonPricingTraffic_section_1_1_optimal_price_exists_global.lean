-- Prove2me | Theorems.hex_5d.hex_33.Thm_CarbonPricingTraffic_section_1_1_optimal_price_exists_global
-- name    : CarbonPricingTraffic.section_1_1_optimal_price_exists_global
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:25:17.575788+00:00
-- url     : https://prove2.me/theorems/5d330c48-2c7b-59db-ae46-2a7086498a08
-- title:
--   Equilibrium curve eventually constant; optimal price over all prices exists
-- statement:
--   Section 1.1 suggests optimizing an objective such as a weighted sum of total travel time and total emission over **all** prices $\lambda\ge0$. This theorem shows that the optimum is attained, by proving that the equilibrium curve becomes constant at high prices.
--
--   Consider a network with edge set $E$ in which each path $p$ uses a set of edges. Edge travel times $t_e$ are **continuous and strictly increasing** in the edge load, and edge emission factors are constants $g_e\ge0$. The path costs and emissions are $\tau_p(x)=\sum_{e\in p}t_e(x_e)$ and $g_p=\sum_{e\in p}g_e$. Let
--   $$T(x)=\sum_p\tau_p(x)x_p,\qquad G(x)=\sum_pg_px_p .$$
--   Then:
--
--   1. **(eventual constancy)** there is a price $t_0\ge0$ such that every equilibrium $x\in\mathrm{WE}(t_0)$ is also an equilibrium at every larger price $\lambda\ge t_0$;
--   2. **(optimal price)** for every continuous objective $F:\mathbb R^2\to\mathbb R$, e.g. $F(T,G)=T+wG$, there is a price $\lambda^*\ge0$ such that $\mathrm{WE}(\lambda^*)\ne\emptyset$ and
--   $$F\bigl(T(x^*),G(x^*)\bigr)\le F\bigl(T(x),G(x)\bigr)$$
--   for every $x^*\in\mathrm{WE}(\lambda^*)$, every $\lambda\ge0$ and every $x\in\mathrm{WE}(\lambda)$.
--
--   Part 1 is the observation used in the proof of Theorem 5.1 ("any equilibrium at $\lambda_{\max}$ remains an equilibrium for all larger prices"). Here it holds for general continuous strictly increasing separable travel times. Beyond the threshold of Corollary 3.1, raising the price changes nothing. So the search for an optimal price reduces to a compact interval, where continuity of the emission and travel-time curves gives a minimizer.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.1, p. 7 (optimizing a weighted sum of travel times and the externality over the set of all prices); Corollary 3.1, p. 13; proof of Theorem 5.1, p. 30

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The equilibrium curve is eventually constant, so an optimal price exists over all prices**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 1.1, p. 7: optimizing "a weighted sum of travel times and the externality, over the set of
all prices λ"; Corollary 3.1, p. 13, and the proof of Theorem 5.1, p. 30: "any equilibrium at λmax
remains an equilibrium for all larger prices"). For separable, continuous, strictly increasing edge
travel times `t_e` and nonnegative constant edge emissions `g_e`: there is a price `t₀ ≥ 0` such that
every equilibrium at `t₀` is an equilibrium at every larger price; and for every continuous objective
`F(T, G)` of the total travel time and the total emission there is a price `λ* ≥ 0` with
`WE(λ*) ≠ ∅` such that every equilibrium at `λ*` is at least as good for `F` as every equilibrium at
every price `λ ≥ 0`. -/
theorem section_1_1_optimal_price_exists_global (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t : E → ℝ → ℝ)
    (hcont : ∀ e, Continuous (t e)) (hmono : ∀ e, StrictMono (t e)) (ge : E → ℝ)
    (hge : ∀ e, 0 ≤ ge e) (F : ℝ → ℝ → ℝ) (hF : Continuous fun q : ℝ × ℝ => F q.1 q.2) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let g0 : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e
    let T : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    (∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ l, t₀ ≤ l → ∀ x ∈ N.WE1 τ g0 t₀, x ∈ N.WE1 τ g0 l) ∧
    ∃ l₀ : ℝ, 0 ≤ l₀ ∧ (N.WE1 τ g0 l₀).Nonempty ∧
      ∀ x₀ ∈ N.WE1 τ g0 l₀, ∀ l : ℝ, 0 ≤ l → ∀ x ∈ N.WE1 τ g0 l,
        F (T x₀) (N.G1 g0 x₀) ≤ F (T x) (N.G1 g0 x) := by sorry

end CarbonPricingTraffic
