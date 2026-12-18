-- Prove2me | Theorems.hex_be.hex_a4.Thm_CarbonPricingTraffic_section_7_robust_pricing
-- name    : CarbonPricingTraffic.section_7_robust_pricing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:51:50.849488+00:00
-- url     : https://prove2.me/theorems/bea4b4a0-e5af-5e95-a071-c5f667102018
-- title:
--   Robust carbon prices under uncertain travel times and emissions
-- statement:
--   Suppose the regulator does not know the travel times and emission factors exactly, but only that they belong to one of finitely many scenarios $s\in S$. In scenario $s$:
--
--   1. the travel times $\tau_s$ are continuous and monotone on the set $F$ of feasible flows, $\langle\tau_s(x)-\tau_s(y),x-y\rangle\ge0$;
--   2. the emission factors $g_s\ge0$ are constant, with total emission $G_s(x)=\sum_{(i,p)}g_{s,i,p}x_{i,p}$;
--   3. the emission budget $B$ is strictly feasible: some feasible flow $y$ has $G_s(y)<B$.
--
--   Then there is a carbon price $t_0\ge0$ such that every price $t\ge t_0$ meets the budget **in every scenario and for every equilibrium**: for all $s\in S$, the set $\mathrm{WE}_s(t)$ of Wardrop equilibria of scenario $s$ at price $t$ is nonempty and
--   $$G_s(x)\le B\qquad\text{for all }x\in\mathrm{WE}_s(t).$$
--
--   The conclusion of the paper asks for pricing rules that are robust both to equilibrium selection and to uncertain travel-time and emission parameters. For finitely many scenarios with monotone travel times and constant emissions, a single price achieves both kinds of robustness, and so does any larger price.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40 ('pricing rules that are robust to equilibrium selection and to uncertain travel-time and emission parameters'); Theorem 4.2, p. 24; Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Robust carbon prices under uncertain travel times and emissions** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion),
p. 40: "It would be useful to develop pricing rules that are robust to equilibrium selection and to
uncertain travel-time and emission parameters"; built on Theorem 4.2, p. 24, and Lemma 4.1, p. 25).
Consider finitely many scenarios `s ∈ S`, each with continuous monotone travel times `τ_s` on `F`
and constant nonnegative emission factors `g_s`, and a budget `B` that is strictly feasible in every
scenario. Then there is a price `t₀ ≥ 0` such that every price `t ≥ t₀` works in every scenario
regardless of equilibrium selection: `WE_s(t)` is nonempty and every `x ∈ WE_s(t)` satisfies
`G_s(x) ≤ B`. -/
theorem section_7_robust_pricing (N : Inst) {S : Type} [Fintype S] (τ : S → N.Flow → N.Flow)
    (hτ : ∀ s, ContinuousOn (τ s) N.feasible)
    (hmon : ∀ s, ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      0 ≤ ∑ ip, (τ s x ip - τ s y ip) * (x ip - y ip))
    (g : S → N.Path → ℝ) (hg : ∀ s ip, 0 ≤ g s ip) (B : ℝ)
    (hB : ∀ s, ∃ y ∈ N.feasible, N.G1 (g s) y < B) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ s : S,
      (N.WE1 (τ s) (g s) t).Nonempty ∧ ∀ x ∈ N.WE1 (τ s) (g s) t, N.G1 (g s) x ≤ B := by sorry

end CarbonPricingTraffic
