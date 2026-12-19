-- Prove2me | Theorems.hex_9d.hex_5a.Thm_CarbonPricingTraffic_section_6_price_units
-- name    : CarbonPricingTraffic.section_6_price_units
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:02:51.387698+00:00
-- url     : https://prove2.me/theorems/9d5adcdd-7422-5f2d-8847-154feacc1be8
-- title:
--   Value of time and emission factors only rescale the price axis
-- statement:
--   Section 6.1 (p. 36) makes two simplifications in the computational study. Edge length is used as a proxy for carbon emissions. And, since comparing prices with travel times requires a value-of-time factor, "we simply consider prices to be measured in time units". This theorem shows that neither choice affects the shape of the results: a value-of-time factor and a uniform emission factor only rescale the price axis.
--
--   **Setting.** Consider a single constant externality $g_{i,p}$ with total externality $G_g(x)=\sum_{(i,p)}g_{i,p}x_{i,p}$. Write $\mathrm{WE}(\tau,g,\lambda)$ for the Wardrop equilibria of the costs $\tau_{i,p}(x)+\lambda g_{i,p}$.
--
--   **Statement.**
--
--   1. **Value of time.** For every $v>0$,
--   $$\mathrm{WE}(v\tau,\,g,\,v\lambda)=\mathrm{WE}(\tau,\,g,\,\lambda).$$
--   Measuring travel times in money, by multiplying them by a value of time $v$, changes the price at which a given equilibrium arises from $\lambda$ to $v\lambda$, and nothing else.
--   2. **Emission factor.** For every $s>0$,
--   $$\mathrm{WE}(\tau,\,s g,\,\lambda)=\mathrm{WE}(\tau,\,g,\,s\lambda)\qquad\text{and}\qquad G_{sg}(x)=s\,G_g(x).$$
--   Suppose the true emissions are a uniform multiple $s$ of edge length (a constant emission factor per kilometre). Then the true emission curve is
--   $$\lambda\mapsto s\cdot G_{\mathrm{length}}\bigl(x(s\lambda)\bigr),$$
--   a rescaling of both axes of the length-based curve.
--
--   Hence the qualitative findings of Section 6 are independent of the unknown value-of-time and emission-factor parameters: monotonicity, the convex-looking emission curves, the relative reductions (e.g. "up to 4.2%"), and the existence of a price attaining a given budget. These parameters affect only the units of the price axis, which matters when the price is to be stated in currency per tonne of CO₂.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.1, p. 36 (edge length as a proxy for carbon emissions; prices measured in time units instead of applying a value-of-time factor)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Units of prices and emissions do not matter** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.1, p. 36: "we use the length of an
edge as a proxy for the carbon emission values"; "to compare prices with travel times, a value of time
factor needs to be considered. As we do not focus on the correct choice of this parameter, we simply
consider prices to be measured in time units"). For a single constant externality `g` and price `λ`:
1. (value of time) for every `v > 0`, `WE(vτ, g, vλ) = WE(τ, g, λ)`: measuring travel times in money
   (multiplying by a value of time `v`) only rescales the price axis;
2. (emission factor) for every `s > 0`, `WE(τ, s·g, λ) = WE(τ, g, sλ)` and `G_{s·g}(x) = s·G_g(x)`:
   if true emissions are a uniform multiple `s` of edge length, then the true emission curve is
   `λ ↦ s · G_length(x(sλ))`, a rescaling of the length-based curve. -/
theorem section_6_price_units (N : Inst) (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ) (lam : ℝ) :
    (∀ v : ℝ, 0 < v → N.WE1 (fun x ip => v * τ x ip) g0 (v * lam) = N.WE1 τ g0 lam) ∧
    ∀ s : ℝ, 0 < s →
      N.WE1 τ (fun ip => s * g0 ip) lam = N.WE1 τ g0 (s * lam) ∧
      ∀ x : N.Flow, N.G1 (fun ip => s * g0 ip) x = s * N.G1 g0 x := by sorry

end CarbonPricingTraffic
