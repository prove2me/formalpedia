-- Prove2me | Theorems.hex_4f.hex_92.Thm_WastefulSignaling_theorem_2
-- name    : WastefulSignaling.theorem_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:23:44.414476+00:00
-- url     : https://prove2.me/theorems/4f9209a0-229f-5677-a06e-bda4720df5cc
-- title:
--   Waste is constant in type iff β̃/σ̃ is constant; then W = ρ/(1+ρ)
-- statement:
--   For every separating equilibrium of a multiplicative environment satisfying Assumption 1: $W$ is constant on $(0,\bar\theta\rangle$ if and only if $\tilde\beta(\theta)/\tilde\sigma(\theta)=\rho$ on $(0,\bar\theta)$ for some constant $\rho>0$; and then $W(\theta)=\tilde\beta(\theta)/(\tilde\beta(\theta)+\tilde\sigma(\theta))$ on $(0,\bar\theta)$ and $W(\theta)=\rho/(1+\rho)$ on $(0,\bar\theta\rangle$.
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
--   - encoding: W(θ) = β̃(θ)/(β̃(θ)+σ̃(θ)) = ρ/(1+ρ) → the first identity at interior types, the second at every θ ∈ (0, θ̄⟩; reason: the elasticities are defined on the interior only
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Theorem 2, p. 10 (PDF p. 11)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio
import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative

open Set
open scoped ENNReal

namespace WastefulSignaling

/-- **Theorem 2** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3,
Theorem 2, p. 10 (PDF p. 11)). Under multiplicative costs, the waste ratio `W(θ)` is constant in
`θ > 0` if and only if the ratio of benefit-to-cost elasticities `β̃(θ)/σ̃(θ) = ρ` for some
constant `ρ > 0`. The waste ratio then is `W(θ) = β̃(θ)/(β̃(θ) + σ̃(θ)) = ρ/(1 + ρ)`.

**Formalization Note.** Both directions of the equivalence, then the value. `W` is constant on
`(0, θ̄⟩`; the elasticity ratio is constant on the interior `(0, θ̄)`. The identity
`W = β̃/(β̃ + σ̃)` is stated at interior types (where the elasticities are defined), `W = ρ/(1+ρ)`
at every `θ ∈ (0, θ̄⟩`. For every separating equilibrium of every multiplicative environment
satisfying Assumption 1. -/
theorem theorem_2 (θbar : ℝ≥0∞) (s : ℝ) (B D : ℝ → ℝ) (S : ℝ → ℝ≥0∞)
    (henv : IsMultiplicativeEnv θbar s B D S) (A : ℝ → ℝ)
    (hA : IsSeparatingEqPure θbar (fun t => s * B t) (mulCost D S) A) :
    ((∃ k : ℝ, ∀ θ ∈ posTypes θbar, waste (fun t => s * B t) (mulCost D S) A θ = k) ↔
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ θ ∈ interiorTypes θbar,
        benefitElasticity B θ / strainElasticity S θ = ρ) ∧
    ∀ ρ : ℝ, 0 < ρ →
      (∀ θ ∈ interiorTypes θbar, benefitElasticity B θ / strainElasticity S θ = ρ) →
      (∀ θ ∈ interiorTypes θbar, waste (fun t => s * B t) (mulCost D S) A θ =
        benefitElasticity B θ / (benefitElasticity B θ + strainElasticity S θ)) ∧
      ∀ θ ∈ posTypes θbar, waste (fun t => s * B t) (mulCost D S) A θ = ρ / (1 + ρ) := by sorry

end WastefulSignaling
