-- Prove2me | Theorems.hex_c1.hex_cd.Thm_CarbonPricingTraffic_section_7_price_corridor_trial_and_error_from_ceiling
-- name    : CarbonPricingTraffic.section_7_price_corridor_trial_and_error_from_ceiling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:33:34.606337+00:00
-- url     : https://prove2.me/theorems/c1cdee4e-8d16-5940-8c9f-37375ef79533
-- title:
--   Corridor trial-and-error pricing from the ceiling
-- statement:
--   This result describes trial-and-error pricing for a single pollutant in a credit market with a price floor and ceiling, when the regulator starts at the ceiling. The price then decreases monotonically to the corridor price determined by the largest market-clearing price.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). Consider a single pollutant with constant per-unit emission factors $g\in\mathbb R^P$, total emissions $G(z)=\sum_pg_pz_p$, and $K=\sum_pg_p^2$. For every price $t\ge0$, let $x(t)\in\mathrm{WE}(\tau+tg)$ be a Wardrop equilibrium.
--
--   Let $B$ be a budget. Let $M$ be the least upper bound of the set
--   $$\{t\ge0:\ G(y)\ge B\text{ for some }y\in\mathrm{WE}(\tau+tg)\}\cup\{0\}.$$
--   For example, when the budget is feasible and binding, $M$ is the largest market-clearing price.
--
--   Let $0\le\ell\le h$ be a price corridor, and let $\alpha>0$ satisfy $\alpha K\le\mu$. Start at the ceiling, $\lambda^0=h$, and run the clamped update
--   $$\lambda^{k+1}=\min\bigl\{h,\ \max\{\ell,\ \lambda^k+\alpha\,(G(x(\lambda^k))-B)\}\bigr\}.$$
--   Then, with $\lambda_c=\min\{h,\max\{\ell,M\}\}$:
--
--   1. The prices are nonincreasing: $\lambda^{k+1}\le\lambda^k$.
--   2. They stay in $[\lambda_c,h]$ for all $k$.
--   3. They converge: $\lambda^k\to\lambda_c$.
--
--   Together with the [companion result for starting at the floor](p2m:theorem/2fa91c46-7443-54fd-9da5-ea75fcf1fb03), this shows that the clamped iteration brackets the corridor prices from both sides.
--
--   **Formalization Note.** The threshold $M$ is given by `IsLUB`, exactly as in the unconstrained "from above" result. The Wardrop sets are `N.WE1 τ g t` and emissions are `N.G1 g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Single-pollutant clamped trial-and-error pricing started at the ceiling `λ₀ = hi` (with `α‖g‖² ≤ μ`) decreases monotonically to `min hi (max lo M)`, where `M` is the largest price at which emissions can still reach the budget. -/
theorem section_7_price_corridor_trial_and_error_from_ceiling (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B α : ℝ) (hα : 0 < α) (hαK : α * ∑ ip, g ip ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (Mx : ℝ)
    (hMx : IsLUB ({t : ℝ | 0 ≤ t ∧ ∃ y ∈ N.WE1 τ g t, B ≤ N.G1 g y} ∪ {0}) Mx)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hlohi : lo ≤ hi)
    (lam : ℕ → ℝ) (h0 : lam 0 = hi)
    (hstep : ∀ k, lam (k + 1) = min hi (max lo (lam k + α * (N.G1 g (xs (lam k)) - B)))) :
    Antitone lam ∧ (∀ k, min hi (max lo Mx) ≤ lam k ∧ lam k ≤ hi) ∧
      Filter.Tendsto lam Filter.atTop (nhds (min hi (max lo Mx))) := by sorry

end CarbonPricingTraffic
