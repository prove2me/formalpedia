-- Prove2me | Theorems.hex_d3.hex_a9.Thm_CarbonPricingTraffic_section_7_price_corridor_binding_regimes
-- name    : CarbonPricingTraffic.section_7_price_corridor_binding_regimes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:49:01.752033+00:00
-- url     : https://prove2.me/theorems/d3a981c2-8f79-544b-9c0f-73c36364b1cf
-- title:
--   Ceiling, floor, and budget regimes of a price corridor
-- statement:
--   This result classifies the three regimes of a single-pollutant credit market with a price floor and ceiling by comparing the budget with the emissions at the two corridor bounds.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). Consider a single pollutant with constant per-unit emission factors $g\in\mathbb R^P$, total emissions $G(z)=\sum_pg_pz_p$, a price corridor $[\ell,h]$, and a budget $B$. Let $x^\ell\in\mathrm{WE}(\tau+\ell g)$ and $x^h\in\mathrm{WE}(\tau+hg)$ be Wardrop equilibria at the floor and ceiling prices.
--
--   Let $(\lambda,x)$ be a corridor equilibrium:
--
--   1. $\ell\le\lambda\le h$ and $x\in\mathrm{WE}(\tau+\lambda g)$;
--   2. $G(x)\ge B$ if $\lambda>\ell$;
--   3. $G(x)\le B$ if $\lambda<h$.
--
--   Then the following hold:
--
--   1. **Ceiling regime.** If $B<G(x^h)$, then $\lambda=h$ and $G(x)>B$. The budget is too tight to be met within the corridor, the price sits at the ceiling, and emissions exceed the cap.
--   2. **Floor regime.** If $G(x^\ell)<B$, then $\lambda=\ell$ and $G(x)<B$. The budget is slack even at the floor, the price sits at the floor, and emissions stay strictly below the cap.
--   3. **Budget regime.** If $G(x^h)\le B\le G(x^\ell)$, then $G(x)=B$ and the cap binds exactly.
--
--   Since $G(x^h)\le G(x^\ell)$, these regimes cover all budgets. The two boundary equilibria therefore tell the regulator in advance which constraint will bind.
--
--   **Formalization Note.** The Wardrop sets are `N.WE1 τ g t` and emissions are `N.G1 g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Lemma 4.1, p. 25 (strong monotonicity and the total externality); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Section 1, p. 3 (ETS-II for road transport)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Single-pollutant price corridor regimes: `B < G(x_hi)` forces the ceiling price, `G(x_lo) < B` forces the floor price, and otherwise the cap binds exactly. -/
theorem section_7_price_corridor_binding_regimes (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B lo hi : ℝ) (xlo xhi : N.Flow)
    (hxlo : xlo ∈ N.WE1 τ g lo) (hxhi : xhi ∈ N.WE1 τ g hi)
    (l : ℝ) (x : N.Flow) (hl : lo ≤ l ∧ l ≤ hi) (hx : x ∈ N.WE1 τ g l)
    (hup : lo < l → B ≤ N.G1 g x) (hdown : l < hi → N.G1 g x ≤ B) :
    (B < N.G1 g xhi → l = hi ∧ B < N.G1 g x) ∧
    (N.G1 g xlo < B → l = lo ∧ N.G1 g x < B) ∧
    (N.G1 g xhi ≤ B → B ≤ N.G1 g xlo → N.G1 g x = B) := by sorry

end CarbonPricingTraffic
