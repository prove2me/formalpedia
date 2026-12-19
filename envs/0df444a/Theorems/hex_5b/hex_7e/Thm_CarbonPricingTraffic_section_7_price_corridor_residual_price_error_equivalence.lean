-- Prove2me | Theorems.hex_5b.hex_7e.Thm_CarbonPricingTraffic_section_7_price_corridor_residual_price_error_equivalence
-- name    : CarbonPricingTraffic.section_7_price_corridor_residual_price_error_equivalence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:18:11.014726+00:00
-- url     : https://prove2.me/theorems/5b7e14cd-5a93-51fa-a84a-efac930e984b
-- title:
--   Corridor pricing: emission residual and price error are equivalent
-- statement:
--   **Corridor pricing: the emission residual is equivalent to the price error when no corridor bound binds.**
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\ell_j,h_j]$. Write $C=\sum_j\|g_j\|^2$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium with $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$:
--
--   1. $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$;
--   2. $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$.
--
--   Suppose the equilibrium price lies strictly inside every corridor, $\ell_j<\lambda^*_j<h_j$. Assume the emission response is $\kappa$-strongly monotone around $\lambda^*$: for all $\lambda\ge0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|^2 .$$
--   Then for every price vector $\lambda\ge0$,
--   $$\kappa\,\|\lambda-\lambda^*\|\ \le\ \|G(x(\lambda))-B\|\qquad\text{and}\qquad\mu\,\|G(x(\lambda))-B\|\ \le\ C\,\|\lambda-\lambda^*\| .$$
--
--   When neither floor nor ceiling binds, the observable excess emissions and the distance to the corridor equilibrium price are therefore equivalent up to the constants $\kappa$ and $C/\mu$.
--
--   **Formalization Note** Norms are Euclidean, written as square roots of sums of squares. Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Two-sided certificate for corridor pricing: if the corridor equilibrium price lies strictly inside every corridor and the emission response is `κ`-strongly monotone, then `κ ‖λ − λ*‖ ≤ ‖G(x(λ)) − B‖` and `μ ‖G(x(λ)) − B‖ ≤ C ‖λ − λ*‖` for every `λ ≥ 0`. -/
theorem section_7_price_corridor_residual_price_error_equivalence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hint : ∀ j, lo j < ls j ∧ ls j < hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (l : J → ℝ) (hl : ∀ j, 0 ≤ l j) :
    κ * Real.sqrt (∑ j, (l j - ls j) ^ 2) ≤
        Real.sqrt (∑ j, (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2) ∧
      μ * Real.sqrt (∑ j, (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2) ≤
        (∑ j, ∑ ip, g j ip ^ 2) * Real.sqrt (∑ j, (l j - ls j) ^ 2) := by sorry

end CarbonPricingTraffic
