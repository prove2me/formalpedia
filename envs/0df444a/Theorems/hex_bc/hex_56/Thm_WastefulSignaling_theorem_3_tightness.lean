-- Prove2me | Theorems.hex_bc.hex_56.Thm_WastefulSignaling_theorem_3_tightness
-- name    : WastefulSignaling.theorem_3_tightness
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:23:55.629562+00:00
-- url     : https://prove2.me/theorems/bc56cabe-5efe-583a-abc6-f3fb29d258d6
-- title:
--   Tightness of Theorem 3: a reversed elasticity is exploited by a common isoelastic S (or B)
-- statement:
--   Let $(s_i,B_i,D_i,S_i)$, $i=1,2$, be multiplicative environments satisfying Assumption 1 and $\tilde\theta\in(0,\bar\theta)$. (a) If $\tilde\beta_2(\tilde\theta)<\tilde\beta_1(\tilde\theta)$, there is $\sigma>0$ such that with the common strain $S_\sigma(\theta)=\theta^{-\sigma}$ both environments $(s_i,B_i,D_i,S_\sigma)$ satisfy Assumption 1 and every pair of their separating equilibria has $W_2(\tilde\theta)<W_1(\tilde\theta)$. (b) Symmetrically, if $\tilde\sigma_2(\tilde\theta)>\tilde\sigma_1(\tilde\theta)$, there is $\beta>0$ such that with the common benefit $B(\theta)=\theta^\beta$ both $(s_i,\theta^\beta,D_i,S_i)$ satisfy Assumption 1 and $W_2(\tilde\theta)<W_1(\tilde\theta)$.
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
--   - generalization: there is a common isoelastic S such that W₂(θ′) < W₁(θ′) at some type θ′ → W₂(θ̃) < W₁(θ̃) at the given type θ̃, and both modified environments satisfy Assumption 1; reason: Appendix C proves the strict inequality at θ̃ itself; taking θ′ = θ̃ gives the Section 3.2 statement, and the Assumption 1 clause makes the conclusion non-vacuous
--   - reading: and symmetrically for the σ̃ condition → if σ̃₂(θ̃) > σ̃₁(θ̃), a common isoelastic benefit B = θ^β gives W₂(θ̃) < W₁(θ̃); reason: Appendix C: 'the argument for the σ̃ condition is analogous'; the analogue of a common isoelastic strain is a common isoelastic benefit
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Section 3.2, p. 11 (PDF p. 12); Appendix C, pp. 22–23 (PDF pp. 23–24)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio
import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative
import Definitions.hex_92.hex_f1.Def_WastefulSignaling_Isoelastic

open Set
open scoped ENNReal

namespace WastefulSignaling

/-- **Tightness of Theorem 3** (Frankel and Kartik, How Wasteful is Signaling?,
arXiv:2601.14454v3, Section 3.2, p. 11 (PDF p. 12), proved in Appendix C, pp. 22–23
(PDF pp. 23–24)). The hypotheses of Theorem 3 are tight: if `β̃₂(θ̃) < β̃₁(θ̃)` for some type
`θ̃`, there is a common strain function `S` — in fact an isoelastic one — such that
`W₂ < W₁` at a type; and symmetrically for the `σ̃` condition.

**Formalization Note.** Two multiplicative environments `(sᵢ, Bᵢ, Dᵢ, Sᵢ)` satisfying
Assumption 1 on `[0, θ̄⟩` and an interior type `θ̃ ∈ (0, θ̄)` (as in Appendix C).
* `β̃` clause: if `β̃₂(θ̃) < β̃₁(θ̃)`, there is `σ > 0` such that, replacing both strains by the
  common `S_σ(θ) = θ^{−σ}`, both environments still satisfy Assumption 1 (so separating equilibria
  exist) and every pair of separating equilibria has `W₂(θ̃) < W₁(θ̃)`.
* `σ̃` clause ("symmetrically", Appendix C: "the argument for the `σ̃` condition is analogous"):
  if `σ̃₂(θ̃) > σ̃₁(θ̃)`, there is `β > 0` such that, replacing both benefits by the common
  `B(θ) = θ^β`, both environments satisfy Assumption 1 and `W₂(θ̃) < W₁(θ̃)`.
The strict inequality is stated at `θ̃` itself, which is what Appendix C proves (Section 3.2 says
"at some type `θ'`"). Stakes and difficulties are kept. -/
theorem theorem_3_tightness (θbar : ℝ≥0∞) (s₁ s₂ : ℝ) (B₁ B₂ D₁ D₂ : ℝ → ℝ)
    (S₁ S₂ : ℝ → ℝ≥0∞)
    (h₁ : IsMultiplicativeEnv θbar s₁ B₁ D₁ S₁) (h₂ : IsMultiplicativeEnv θbar s₂ B₂ D₂ S₂)
    (θt : ℝ) (hθt : θt ∈ interiorTypes θbar) :
    (benefitElasticity B₂ θt < benefitElasticity B₁ θt →
      ∃ σ : ℝ, 0 < σ ∧
        IsMultiplicativeEnv θbar s₁ B₁ D₁ (isoStrain σ) ∧
        IsMultiplicativeEnv θbar s₂ B₂ D₂ (isoStrain σ) ∧
        ∀ A₁ A₂ : ℝ → ℝ,
          IsSeparatingEqPure θbar (fun t => s₁ * B₁ t) (mulCost D₁ (isoStrain σ)) A₁ →
          IsSeparatingEqPure θbar (fun t => s₂ * B₂ t) (mulCost D₂ (isoStrain σ)) A₂ →
          waste (fun t => s₂ * B₂ t) (mulCost D₂ (isoStrain σ)) A₂ θt <
            waste (fun t => s₁ * B₁ t) (mulCost D₁ (isoStrain σ)) A₁ θt) ∧
    (strainElasticity S₁ θt < strainElasticity S₂ θt →
      ∃ β : ℝ, 0 < β ∧
        IsMultiplicativeEnv θbar s₁ (fun t => t ^ β) D₁ S₁ ∧
        IsMultiplicativeEnv θbar s₂ (fun t => t ^ β) D₂ S₂ ∧
        ∀ A₁ A₂ : ℝ → ℝ,
          IsSeparatingEqPure θbar (fun t => s₁ * t ^ β) (mulCost D₁ S₁) A₁ →
          IsSeparatingEqPure θbar (fun t => s₂ * t ^ β) (mulCost D₂ S₂) A₂ →
          waste (fun t => s₂ * t ^ β) (mulCost D₂ S₂) A₂ θt <
            waste (fun t => s₁ * t ^ β) (mulCost D₁ S₁) A₁ θt) := by sorry

end WastefulSignaling
