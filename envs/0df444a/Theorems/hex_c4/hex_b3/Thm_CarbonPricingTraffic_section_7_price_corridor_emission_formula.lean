-- Prove2me | Theorems.hex_c4.hex_b3.Thm_CarbonPricingTraffic_section_7_price_corridor_emission_formula
-- name    : CarbonPricingTraffic.section_7_price_corridor_emission_formula
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:43:00.043615+00:00
-- url     : https://prove2.me/theorems/c4b38f45-90da-507e-8e6e-cd232550b30e
-- title:
--   Corridor emissions: the budget clamped between ceiling and floor emissions
-- statement:
--   This result gives a closed formula for the emissions of a single-pollutant credit market with a price floor and a price ceiling: equilibrium emissions are the budget clamped between the emissions at the ceiling price and at the floor price.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). Consider a single pollutant with constant per-unit emission factors $g\in\mathbb R^P$ and total emissions $G(z)=\sum_pg_pz_p$. Let $[\ell,h]$ be a price corridor and $B$ a budget.
--
--   Let $x^\ell\in\mathrm{WE}(\tau+\ell g)$ and $x^h\in\mathrm{WE}(\tau+hg)$ be Wardrop equilibria at the floor and ceiling prices. Let $(\lambda,x)$ be a corridor equilibrium:
--
--   1. $\ell\le\lambda\le h$ and $x\in\mathrm{WE}(\tau+\lambda g)$;
--   2. $G(x)\ge B$ if $\lambda>\ell$;
--   3. $G(x)\le B$ if $\lambda<h$.
--
--   Then
--   $$G(x)\ =\ \min\Bigl\{G(x^\ell),\ \max\bigl\{G(x^h),\ B\bigr\}\Bigr\}.$$
--
--   In words, three regimes are possible:
--
--   - if the budget is reachable within the corridor, emissions equal the budget;
--   - if the budget is too generous, emissions settle at the floor level $G(x^\ell)$;
--   - if the budget is too tight, emissions settle at the ceiling level $G(x^h)$.
--
--   The formula depends only on the two boundary equilibria and on $B$. It is the emission-level counterpart of the [clamped-price characterization of corridor equilibria](p2m:theorem/f89af7d2-12a0-5070-a0d3-e82bcf24f6a1).
--
--   **Formalization Note.** The Wardrop sets are `N.WE1 τ g t` and emissions are `N.G1 g`. The bounds $\ell,h$ are arbitrary reals subject only to $\ell\le\lambda\le h$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Lemma 4.1, p. 25 (strong monotonicity and the total externality); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Section 1, p. 3 (ETS-II for road transport)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Single-pollutant price corridor: equilibrium emissions are the budget clamped between the emissions at the ceiling and floor prices, `G(x) = min G(x_lo) (max G(x_hi) B)`. -/
theorem section_7_price_corridor_emission_formula (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B lo hi : ℝ) (xlo xhi : N.Flow)
    (hxlo : xlo ∈ N.WE1 τ g lo) (hxhi : xhi ∈ N.WE1 τ g hi)
    (l : ℝ) (x : N.Flow) (hl : lo ≤ l ∧ l ≤ hi) (hx : x ∈ N.WE1 τ g l)
    (hup : lo < l → B ≤ N.G1 g x) (hdown : l < hi → N.G1 g x ≤ B) :
    N.G1 g x = min (N.G1 g xlo) (max (N.G1 g xhi) B) := by sorry

end CarbonPricingTraffic
