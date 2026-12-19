-- Prove2me | Theorems.hex_66.hex_53.Thm_CarbonPricingTraffic_section_7_robust_emission_scaling
-- name    : CarbonPricingTraffic.section_7_robust_emission_scaling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:16:08.755595+00:00
-- url     : https://prove2.me/theorems/6653473f-ee60-5f98-8313-14a358edc702
-- title:
--   Robust carbon price under uncertain emission-factor scale
-- statement:
--   Section 7 of the paper lists as an open direction "pricing rules that are robust to equilibrium selection and to uncertain travel-time and emission parameters". This theorem gives such a rule when the emission factors are known only up to a common scale. That is the typical situation when a distance proxy is calibrated with an uncertain fleet-average emission rate per kilometre.
--
--   Consider a non-atomic routing game with path travel times $\tau$ that are monotone on the feasible flows. The nominal emission factors are $g^0_p\ge0$; the true factors are $\kappa g^0_p$ for an unknown $\kappa\in[\kappa_1,\kappa_2]$ with $\kappa_1>0$. For factors $h$ and price $\lambda$, write $\mathrm{WE}_h(\lambda)$ for the Wardrop equilibria with respect to $\tau_p+\lambda h_p$, and $G_h(x)=\sum_p h_p x_p$ for the total emission.
--
--   1. **Scaling.** Pricing the true emissions at $\lambda$ is the same as pricing the nominal emissions at $\kappa\lambda$:
--
--   $$
--   \mathrm{WE}_{\kappa g^0}(\lambda)=\mathrm{WE}_{g^0}(\kappa\lambda)\qquad\text{for all }\kappa,\lambda\in\mathbb R.
--   $$
--
--   2. **Robust certificate.** Let $\lambda\ge0$ and $B\in\mathbb R$. Suppose $\mathrm{WE}_{g^0}(\kappa_1\lambda)$ is nonempty and every flow $y$ in it satisfies
--
--   $$
--   \kappa_2\,G_{g^0}(y)\le B .
--   $$
--
--   Then, for every $\kappa\in[\kappa_1,\kappa_2]$, every equilibrium $x\in\mathrm{WE}_{\kappa g^0}(\lambda)$ of the true game satisfies $G_{\kappa g^0}(x)\le B$.
--
--   So the regulator can certify a price against all scale scenarios and all equilibrium selections at once. It suffices to evaluate the nominal game at the pessimistic price $\kappa_1\lambda$ and the pessimistic factor $\kappa_2$.
--
--
--   **Citation note.** The page reference in the Lean docstring is off; the correct reference is Lemma 4.1 (p. 25) of arXiv:2508.09280v2.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: pricing rules robust to equilibrium selection and uncertain emission parameters; Lemma 4.1 (p. 25)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **A robust carbon price under uncertain emission factors** (Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: "It would
be useful to develop pricing rules that are robust to equilibrium selection and to uncertain
travel-time and emission parameters"; Lemma 4.1, p. 16). Let the travel times be monotone and
the nominal emission factors `g0 ≥ 0` be known only up to a common scale: the true factors are
`κ g0` for an unknown `κ ∈ [κ₁, κ₂]`, `κ₁ > 0`. Then
1. pricing the true emissions at `λ` is pricing the nominal emissions at `κ λ`:
   `WE_{κ g0}(λ) = WE_{g0}(κ λ)` for every `κ > 0`;
2. (robust certificate) if `λ ≥ 0`, `WE_{g0}(κ₁ λ)` is nonempty and every flow in it has
   `κ₂ G_{g0} ≤ B`, then for every `κ ∈ [κ₁, κ₂]` every equilibrium of the true game at price
   `λ` has true emission `G_{κ g0} ≤ B`, whichever equilibrium is selected. -/
theorem section_7_robust_emission_scaling (N : Inst) (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (hg : ∀ ip, 0 ≤ g0 ip) :
    (∀ κ lam : ℝ, N.WE1 τ (fun ip => κ * g0 ip) lam = N.WE1 τ g0 (κ * lam)) ∧
    (∀ κ₁ κ₂ lam B : ℝ, 0 < κ₁ → 0 ≤ lam → (N.WE1 τ g0 (κ₁ * lam)).Nonempty →
      (∀ y ∈ N.WE1 τ g0 (κ₁ * lam), κ₂ * N.G1 g0 y ≤ B) →
      ∀ κ ∈ Set.Icc κ₁ κ₂, ∀ x ∈ N.WE1 τ (fun ip => κ * g0 ip) lam,
        N.G1 (fun ip => κ * g0 ip) x ≤ B) := by sorry

end CarbonPricingTraffic
