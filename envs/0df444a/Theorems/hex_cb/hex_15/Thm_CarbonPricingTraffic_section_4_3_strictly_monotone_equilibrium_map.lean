-- Prove2me | Theorems.hex_cb.hex_15.Thm_CarbonPricingTraffic_section_4_3_strictly_monotone_equilibrium_map
-- name    : CarbonPricingTraffic.section_4_3_strictly_monotone_equilibrium_map
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:42:16.678147+00:00
-- url     : https://prove2.me/theorems/cb159284-4078-58c2-b87d-ea5ff9d5f03f
-- title:
--   Strictly monotone travel times: continuous equilibrium curve, exact budgets
-- statement:
--   Let the travel times $\tau$ be continuous and **strictly monotone** on the set $F$ of feasible flows,
--   $$\langle\tau(x)-\tau(y),\,x-y\rangle>0\qquad\text{for all distinct }x,y\in F,$$
--   and let the externalities be constant, $g_{i,p,j}(x)=g^0_{i,p,j}$. Then:
--
--   1. for every price vector $\lambda\in\mathbb R^J$ there is exactly one Wardrop equilibrium $x(\lambda)$, i.e. $\mathrm{WE}(\lambda)=\{x(\lambda)\}$, and the map $\lambda\mapsto x(\lambda)$ is continuous;
--   2. for a single externality class with factors $g^1$: if $t_1\le t_2$, some equilibrium at price $t_2$ respects the budget, $G(x)\le B$, and some equilibrium at price $t_1$ has $G(x)\ge B$, then there is a price $t\in[t_1,t_2]$ that meets the budget exactly, $G(x)=B$ for every $x\in\mathrm{WE}(t)$.
--
--   Section 5 uses that for strictly increasing travel times the equilibrium is unique for each $\lambda$, and studies the curve $\lambda\mapsto x(\lambda)$ (Theorem 5.1 for piecewise affine costs). This statement gives the existence and continuity of this curve for arbitrary strictly monotone, possibly asymmetric, travel times. Part 2 shows that the budget can then be met with equality, not only respected.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5, p. 26 ('the cost functions are strictly increasing and, therefore, the edge loads of a Wardrop equilibrium are unique for every fixed λ ≥ 0 ... compute a function λ ↦ x(λ)') and Theorem 5.1, p. 27 (continuous equilibrium curve), generalized to strictly monotone travel times; Section 4.3, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Strictly monotone travel times: the equilibrium map is single-valued and continuous, and every
intermediate budget is met exactly** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Section 4.3, p. 25, Section 5, p. 26, and Theorem 5.1, p. 27: for strictly
increasing travel times the Wardrop equilibrium `x(λ)` is unique and the search for a price meeting
the budget is over the curve `λ ↦ x(λ)`; here for general strictly monotone travel times). Let `τ`
be continuous and strictly monotone on `F` (`⟨τ(x) − τ(y), x − y⟩ > 0` for distinct `x, y ∈ F`)
and let the externalities be constant.
1. For every price vector `λ` the set `WE(λ)` is a singleton `{x(λ)}`, and `λ ↦ x(λ)` is continuous.
2. For a single class with factors `g1`, if `t₁ ≤ t₂`, an equilibrium at `t₂` respects `B` and an
   equilibrium at `t₁` has externality at least `B`, then some price `t ∈ [t₁, t₂]` meets the budget
   exactly: every `x ∈ WE(t)` has `G(x) = B`. -/
theorem section_4_3_strictly_monotone_equilibrium_map (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) :
    (∃ xf : (J → ℝ) → N.Flow, (∀ l, N.WE τ (Inst.constExt g0) l = {xf l}) ∧ Continuous xf) ∧
    ∀ (g1 : N.Path → ℝ) (t₁ t₂ B : ℝ), t₁ ≤ t₂ → (∃ x ∈ N.WE1 τ g1 t₂, N.G1 g1 x ≤ B) →
      (∃ x ∈ N.WE1 τ g1 t₁, B ≤ N.G1 g1 x) →
      ∃ t ∈ Set.Icc t₁ t₂, ∀ x ∈ N.WE1 τ g1 t, N.G1 g1 x = B := by sorry

end CarbonPricingTraffic
