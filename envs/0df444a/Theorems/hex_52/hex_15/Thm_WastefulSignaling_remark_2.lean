-- Prove2me | Theorems.hex_52.hex_15.Thm_WastefulSignaling_remark_2
-- name    : WastefulSignaling.remark_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:21:36.676741+00:00
-- url     : https://prove2.me/theorems/521576c1-3799-5bc6-b06d-9d90beed572d
-- title:
--   General costs: waste is constant iff β̃/σ̃_A is constant; then W = ρ/(1+ρ)
-- statement:
--   Let $(V,C)$ satisfy Assumption 1 with $C$ differentiable in $\theta$ and $C_\theta$ continuous, and $A$ a separating equilibrium. Then $W$ is constant on $(0,\bar\theta\rangle$ if and only if $\tilde\beta(\theta)/\tilde\sigma_A(\theta)$ is constant on $(0,\bar\theta)$; and if $\tilde\beta/\tilde\sigma_A\equiv\rho$ there, then $W\equiv\rho/(1+\rho)$ on $(0,\bar\theta\rangle$.
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Remark 2, p. 30 (PDF p. 31)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio
import Definitions.hex_19.hex_58.Def_WastefulSignaling_OnPathElasticity

open Set
open scoped ENNReal

namespace WastefulSignaling

/-- **Remark 2** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Remark 2,
p. 30 (PDF p. 31)). Generalization of Theorem 2 to non-multiplicative costs: waste is constant
in type if and only if the ratio `β̃(θ)/σ̃_A(θ)` is constant on `(0, θ̄)`; if `β̃/σ̃_A ≡ ρ`, the
waste ratio coincides with the constant solution `ρ/(1 + ρ)`.

**Formalization Note.** General costs satisfying Assumption 1 and the Appendix C condition
`CostThetaRegular`; `A` any separating equilibrium. `W` is constant on `(0, θ̄⟩`, the ratio on
`(0, θ̄)`. -/
theorem remark_2 (θbar : ℝ≥0∞) (V : ℝ → ℝ) (C : ℝ → ℝ → ℝ≥0∞)
    (hA1 : Assumption1 θbar V C) (hreg : CostThetaRegular θbar C) (A : ℝ → ℝ)
    (hA : IsSeparatingEqPure θbar V C A) :
    ((∃ k : ℝ, ∀ θ ∈ posTypes θbar, waste V C A θ = k) ↔
      ∃ ρ : ℝ, ∀ θ ∈ interiorTypes θbar,
        benefitElasticity V θ / onPathElasticity C A θ = ρ) ∧
    ∀ ρ : ℝ, (∀ θ ∈ interiorTypes θbar, benefitElasticity V θ / onPathElasticity C A θ = ρ) →
      ∀ θ ∈ posTypes θbar, waste V C A θ = ρ / (1 + ρ) := by sorry

end WastefulSignaling
