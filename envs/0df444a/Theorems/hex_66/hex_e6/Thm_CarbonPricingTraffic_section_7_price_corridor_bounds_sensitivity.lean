-- Prove2me | Theorems.hex_66.hex_e6.Thm_CarbonPricingTraffic_section_7_price_corridor_bounds_sensitivity
-- name    : CarbonPricingTraffic.section_7_price_corridor_bounds_sensitivity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:57:38.656323+00:00
-- url     : https://prove2.me/theorems/66e6a616-0cd7-5c0a-b29e-f928bb3bf597
-- title:
--   Corridor emissions are Lipschitz in the floor and ceiling
-- statement:
--   This result measures how much the emissions of a single-pollutant credit market with a price floor and a price ceiling can change when the corridor itself is moved.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). Consider a single pollutant with constant per-unit emission factors $g\in\mathbb R^P$ and total emissions $G(z)=\sum_p g_p z_p$. Write $\|g\|^2=\sum_p g_p^2$.
--
--   Fix a reference price $m\in\mathbb R$, for instance the minimal market-clearing price of a budget. Consider two corridors $[\ell,h]$ and $[\ell',h']$ and the clamped prices
--   $$\lambda=\min\{h,\max\{\ell,m\}\},\qquad \lambda'=\min\{h',\max\{\ell',m\}\}.$$
--   Let $x\in\mathrm{WE}(\tau+\lambda g)$ and $y\in\mathrm{WE}(\tau+\lambda' g)$ be Wardrop equilibria for the priced costs. Then:
--
--   1. The emissions are Lipschitz in the corridor bounds:
--   $$\mu\,|G(y)-G(x)|\ \le\ \max\{|\ell'-\ell|,\ |h'-h|\}\,\|g\|^2 .$$
--   2. Raising the corridor never raises emissions: if $\ell\le\ell'$ and $h\le h'$, then $G(y)\le G(x)$.
--
--   By the [clamped-minimal-price result](p2m:theorem/d730f189-a616-590f-9dff-c240e5ec3a70), when $m$ is the minimal market price the clamped price is the corridor-equilibrium price. The theorem therefore says that a regulator who moves the floor and the ceiling by at most $\delta$ changes equilibrium emissions by at most $\delta\|g\|^2/\mu$. Moving both bounds upward can only lower emissions.
--
--   **Formalization Note.** The statement holds for an arbitrary real $m$ and arbitrary real bounds, with no ordering between $\ell$ and $h$ required, since only the clamped prices enter. The Wardrop sets are `N.WE1 τ g t` and the emissions are `N.G1 g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Lemma 4.1, p. 25 (strong monotonicity and the total externality); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Section 1, p. 3 (ETS-II for road transport)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Single-pollutant corridor: emissions at the clamped price `min hi (max lo m)` are Lipschitz in the corridor bounds `(lo, hi)` with constant `‖g‖²/μ`, and weakly decreasing when both bounds rise. -/
theorem section_7_price_corridor_bounds_sensitivity (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (m lo hi lo' hi' : ℝ) (x y : N.Flow)
    (hx : x ∈ N.WE1 τ g (min hi (max lo m))) (hy : y ∈ N.WE1 τ g (min hi' (max lo' m))) :
    μ * |N.G1 g y - N.G1 g x| ≤ max |lo' - lo| |hi' - hi| * ∑ ip, g ip ^ 2 ∧
    (lo ≤ lo' → hi ≤ hi' → N.G1 g y ≤ N.G1 g x) := by sorry

end CarbonPricingTraffic
