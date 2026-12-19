-- Prove2me | Theorems.hex_c7.hex_51.Thm_CarbonPricingTraffic_section_7_price_corridor_budget_comparative_statics
-- name    : CarbonPricingTraffic.section_7_price_corridor_budget_comparative_statics
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:30:19.117475+00:00
-- url     : https://prove2.me/theorems/c7517db8-0653-523f-804b-8869c5741c53
-- title:
--   Corridor comparative statics: looser budget, more emissions, lower price
-- statement:
--   This result gives the comparative statics of a single-pollutant credit market with a price floor and a price ceiling: a larger budget never lowers emissions, and a strictly larger budget never raises the price.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). Consider a single pollutant with constant per-unit emission factors $g\in\mathbb R^P$ and total emissions $G(z)=\sum_pg_pz_p$, and a price corridor $[\ell,h]$.
--
--   For a budget $B$, a corridor equilibrium is a pair $(\lambda,x)$ with:
--
--   1. $\ell\le\lambda\le h$ and $x\in\mathrm{WE}(\tau+\lambda g)$;
--   2. $G(x)\ge B$ if $\lambda>\ell$;
--   3. $G(x)\le B$ if $\lambda<h$.
--
--   Let $(\lambda^1,x^1)$ be a corridor equilibrium for the budget $B^1$ and $(\lambda^2,x^2)$ one for the budget $B^2$, both with the same corridor. Then:
--
--   1. If $B^1\le B^2$, then $G(x^1)\le G(x^2)$.
--   2. If $B^1<B^2$, then $\lambda^2\le\lambda^1$.
--
--   Loosening the cap therefore weakly increases equilibrium emissions and weakly lowers the credit price, even when the floor or the ceiling binds. This is the single-pollutant, sign-level counterpart of the [quantitative budget-sensitivity bound for corridor equilibria](p2m:theorem/6f2acfe8-f317-56a5-83e6-f5aaa45d4ffb).
--
--   **Formalization Note.** The Wardrop sets are `N.WE1 τ g t` and emissions are `N.G1 g`. The corridor bounds are arbitrary reals.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Lemma 4.1, p. 25 (strong monotonicity and the total externality); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Section 1, p. 3 (ETS-II for road transport)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Single-pollutant price corridor, comparative statics in the budget: `B₁ ≤ B₂` gives `G(x₁) ≤ G(x₂)`, and `B₁ < B₂` gives `λ₂ ≤ λ₁`. -/
theorem section_7_price_corridor_budget_comparative_statics (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (lo hi B₁ B₂ l₁ l₂ : ℝ) (x₁ x₂ : N.Flow)
    (h₁ : lo ≤ l₁ ∧ l₁ ≤ hi) (h₂ : lo ≤ l₂ ∧ l₂ ≤ hi)
    (hx₁ : x₁ ∈ N.WE1 τ g l₁) (hx₂ : x₂ ∈ N.WE1 τ g l₂)
    (hup₁ : lo < l₁ → B₁ ≤ N.G1 g x₁) (hdown₁ : l₁ < hi → N.G1 g x₁ ≤ B₁)
    (hup₂ : lo < l₂ → B₂ ≤ N.G1 g x₂) (hdown₂ : l₂ < hi → N.G1 g x₂ ≤ B₂) :
    (B₁ ≤ B₂ → N.G1 g x₁ ≤ N.G1 g x₂) ∧ (B₁ < B₂ → l₂ ≤ l₁) := by sorry

end CarbonPricingTraffic
