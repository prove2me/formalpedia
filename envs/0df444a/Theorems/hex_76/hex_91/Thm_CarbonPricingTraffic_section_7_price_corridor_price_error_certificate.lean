-- Prove2me | Theorems.hex_76.hex_91.Thm_CarbonPricingTraffic_section_7_price_corridor_price_error_certificate
-- name    : CarbonPricingTraffic.section_7_price_corridor_price_error_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:15:18.957436+00:00
-- url     : https://prove2.me/theorems/76912562-239d-5386-a106-d6a1208ecfda
-- title:
--   Corridor pricing: a computable certificate for the price error
-- statement:
--   **Corridor pricing: a computable certificate for the price error when the equilibrium price is strictly inside every corridor.**
--
--   Consider pollutants $j\in J$ with constant emission factors $g_j$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\ell_j,h_j]$. For each price vector $\lambda\ge0$, let $x(\lambda)$ be the induced traffic flow. Let $(\lambda^*,x^*)$ satisfy the corridor equilibrium conditions:
--
--   1. $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$;
--   2. $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$.
--
--   Suppose the equilibrium price lies strictly inside every corridor: $\ell_j<\lambda^*_j<h_j$ for all $j$. Assume the emission response is $\kappa$-strongly monotone around $\lambda^*$: for all $\lambda\ge0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)\bigl(G_j(x(\lambda))-G_j(x^*)\bigr)\le-\kappa\|\lambda-\lambda^*\|^2 .$$
--   Then for every price vector $\lambda\ge0$,
--   $$\kappa\,\|\lambda-\lambda^*\|\ \le\ \bigl\|G(x(\lambda))-B\bigr\| .$$
--
--   In this regime neither the floor nor the ceiling binds, and the corridor market behaves like a pure cap-and-trade market. The observed excess emissions $\|G(x(\lambda))-B\|$ then certify the distance of the current price from the corridor equilibrium price. In particular $\|\lambda-\lambda^*\|\le\varepsilon$ once $\|G(x(\lambda))-B\|\le\kappa\varepsilon$.
--
--   **Formalization Note** Norms are Euclidean, written as square roots of sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The map $\lambda\mapsto x(\lambda)$ is an arbitrary function `xs`; all the needed information about it is contained in the strong-monotonicity hypothesis.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- A-posteriori price-error certificate for corridor pricing: if the corridor equilibrium price lies strictly inside every corridor and the emission response is `κ`-strongly monotone around `λ*`, then `κ ‖λ − λ*‖ ≤ ‖G(x(λ)) − B‖` for every `λ ≥ 0`. -/
theorem section_7_price_corridor_price_error_certificate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (ls : J → ℝ) (xstar : N.Flow)
    (lo hi : J → ℝ) (hint : ∀ j, lo j < ls j ∧ ls j < hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (l : J → ℝ) (hl : ∀ j, 0 ≤ l j) :
    κ * Real.sqrt (∑ j, (l j - ls j) ^ 2) ≤
      Real.sqrt (∑ j, (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2) := by sorry

end CarbonPricingTraffic
