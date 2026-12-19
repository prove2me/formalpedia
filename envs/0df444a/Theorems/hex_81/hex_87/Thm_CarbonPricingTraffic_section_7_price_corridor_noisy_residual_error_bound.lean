-- Prove2me | Theorems.hex_81.hex_87.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_residual_error_bound
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_residual_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:13:39.009892+00:00
-- url     : https://prove2.me/theorems/818793a3-c0c4-5a40-9588-7a334009f6c1
-- title:
--   Corridor pricing: a price-error certificate from noisy observations
-- statement:
--   **Corridor pricing: a price-error certificate from noisy emission observations.**
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\ell_j,h_j]$ with $\ell_j\ge0$. Write $C=\sum_j\|g_j\|^2$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell\le\lambda^*\le h$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$;
--   3. $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$.
--
--   Assume the emission response is $\kappa$-strongly monotone around $\lambda^*$: for all $\lambda\ge0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|^2 .$$
--   Also assume $\alpha>0$, $\alpha\kappa\le1$ and $\alpha C^2\le\kappa\mu^2$. At a price vector $\lambda\ge0$, the regulator observes emissions $o$ with $\|o-G(x(\lambda))\|\le V$, and computes the tentative clamped update
--   $$\tilde P(\lambda)_j=\min\bigl\{h_j,\ \max\{\ell_j,\ \lambda_j+\alpha(o_j-B_j)\}\bigr\}.$$
--   Then, with $q=\sqrt{1-\alpha\kappa}$,
--   $$(1-q)\,\|\lambda-\lambda^*\|\ \le\ \|\lambda-\tilde P(\lambda)\|+\alpha V .$$
--
--   The right-hand side uses only noisy emission data. When $\kappa>0$, it certifies how far a corridor price is from the corridor equilibrium price, and so gives a stopping rule for noisy corridor pricing.
--
--   **Formalization Note** Norms are Euclidean, written as square roots of sums of squares. Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Noisy residual certificate for corridor pricing: under the hypotheses of the corridor linear rate, if the observed emissions satisfy `‖o − G(x(λ))‖ ≤ V` and `P̃(λ)_j = min(h_j, max(ℓ_j, λ_j + α (o_j − B_j)))`, then `(1 − √(1 − α κ)) ‖λ − λ*‖ ≤ ‖λ − P̃(λ)‖ + α V`. -/
theorem section_7_price_corridor_noisy_residual_error_bound (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (l : J → ℝ) (hl : ∀ j, 0 ≤ l j) (o : J → ℝ) (V : ℝ)
    (hV : Real.sqrt (∑ j, (o j - Inst.totalExt (Inst.constExt g) j (xs l)) ^ 2) ≤ V) :
    (1 - Real.sqrt (1 - α * κ)) * Real.sqrt (∑ j, (l j - ls j) ^ 2) ≤
      Real.sqrt (∑ j, (l j - min (hi j) (max (lo j) (l j + α * (o j - B j)))) ^ 2) + α * V := by sorry

end CarbonPricingTraffic
