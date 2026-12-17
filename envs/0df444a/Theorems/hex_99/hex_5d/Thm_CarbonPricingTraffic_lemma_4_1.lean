-- Prove2me | Theorems.hex_99.hex_5d.Thm_CarbonPricingTraffic_lemma_4_1
-- name    : CarbonPricingTraffic.lemma_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:27:10.752117+00:00
-- url     : https://prove2.me/theorems/995d6415-3403-5064-af57-2b4df7f0f415
-- title:
--   Lemma 4.1 — one class, constant externalities: total externality decreases and potential increases in the price
-- statement:
--   Assume $|J|=1$, $\tau$ has a convex potential $\Phi$ and all $g_{i,p}$ are constant (nonnegative). Then for all prices $0\le\lambda_1<\lambda_2$ and Wardrop equilibria $x_1\in\mathrm{WE}(\lambda_1)$, $x_2\in\mathrm{WE}(\lambda_2)$: $G(x_1)\ge G(x_2)$ and $\Phi(x_1)\le\Phi(x_2)$.
--
--   Differences from the source:
--   - generalization: P_i is the set of simple s_i–t_i paths of a directed graph in which t_i is reachable from s_i → P_i is any finite nonempty type of paths per commodity (Inst); reason: Sections 3–4 use only the commodity/path structure; every network with t_i reachable from s_i is such an instance (PANetwork.toInst), so the statement specializes to the source
--   - reading: all g_{i,p} constant (no sign stated) → constant factors g0 (i,p) ≥ 0 (hg0); reason: Section 2's model (p. 9) has externality functions g_{i,p,j} : F → ℝ_{≥0}; only Section 3 announces general g : F → ℝ (p. 10), and Section 4 (p. 18) states no sign, so the model's standing assumption applies
--   - encoding: |J| = 1 with constant externality factors g_{i,p} → J = Unit, Inst.single g0 with scalar price t; reason: Lean convention for a single externality class; same instances
--   - encoding: Φ, Ψ_j : ℝ^P_{≥0} → ℝ differentiable with τ = ∇Φ, g_j = ∇Ψ_j on F → DifferentiableOn on Set.Ici 0 (derivatives within the orthant) and fderivWithin … (Pi.single a 1) = τ x a for x ∈ F (IsConvexPotential N.feasible); reason: derivatives on the closed orthant are within-derivatives, unique there (convex with nonempty interior); same instances
--   - encoding: functions F → ℝ^P (travel times, externalities), continuity on F → total functions Flow → Flow of which only the values on F are used; ContinuousOn … N.feasible; reason: Lean convention; values off F never enter any notion, so the instances are the same
-- source:
--   Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Lemma 4.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Lemma 4.1, p. 25). Assume `|J| = 1`, `τ` has a convex potential `Φ`
and all `g_{i,p}` are constant. Then for every `λ_1 < λ_2` with Wardrop equilibria
`x_1 ∈ WE(λ_1)` and `x_2 ∈ WE(λ_2)`, `G(x_1) ≥ G(x_2)` and `Φ(x_1) ≤ Φ(x_2)`.

**Formalization Note.** One externality class is `J = Unit` with constant factors `g0 (i,p) ≥ 0`
(Section 2) and scalar prices; prices lie in `ℝ_{≥0}` (`0 ≤ λ_1`). Convex potential as in
Definition 4.1. -/
theorem lemma_4_1 (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip)
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE1 τ g0 t₁) (hx₂ : x₂ ∈ N.WE1 τ g0 t₂) :
    N.G1 g0 x₂ ≤ N.G1 g0 x₁ ∧ Φ x₁ ≤ Φ x₂ := by sorry

end CarbonPricingTraffic
