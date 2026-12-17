-- Prove2me | Theorems.hex_ba.hex_87.Thm_WastefulSignaling_theorem_3_strict
-- name    : WastefulSignaling.theorem_3_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:23:44.645103+00:00
-- url     : https://prove2.me/theorems/ba87630f-677c-5671-b50d-39a65ea6cf94
-- title:
--   Strict version of Theorem 3 (footnote 12): a strict elasticity ranking on positive measure gives strictly higher waste
-- statement:
--   Let $(s_i,B_i,D_i,S_i)$, $i=1,2$, be multiplicative environments satisfying Assumption 1 on the same $[0,\bar\theta\rangle$, with separating equilibria $A_i$, and let $\theta'\in(0,\bar\theta\rangle$. If $\tilde\beta_2(\theta)\ge\tilde\beta_1(\theta)$ and $\tilde\sigma_2(\theta)\le\tilde\sigma_1(\theta)$ for all $\theta\in(0,\theta')$, and in addition $\tilde\beta_2>\tilde\beta_1$ or $\tilde\sigma_2<\tilde\sigma_1$ on a subset of $(0,\theta')$ of positive Lebesgue measure, then $W_2(\theta')>W_1(\theta')$.
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
--   - encoding: either elasticity hypothesis holds strictly on a positive measure of types below θ′ → the set of θ ∈ (0, θ′) where β̃₁(θ) < β̃₂(θ), or the set where σ̃₂(θ) < σ̃₁(θ), has positive Lebesgue (outer) measure `volume`; reason: Lean convention for "positive measure"; same instances
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, footnote 12, p. 10 (PDF p. 11)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio
import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative

open Set MeasureTheory
open scoped ENNReal

namespace WastefulSignaling

/-- **Footnote 12: strict version of Theorem 3** (Frankel and Kartik, How Wasteful is
Signaling?, arXiv:2601.14454v3, footnote 12, p. 10 (PDF p. 11)). Under the hypotheses of
Theorem 3, if, in addition, either of the elasticity hypotheses holds strictly on a positive
measure of types below `θ'`, then `W₂(θ') > W₁(θ')`.

**Formalization Note.** The setting is that of `theorem_3`: two multiplicative environments
`(sᵢ, Bᵢ, Dᵢ, Sᵢ)` on the same type space `[0, θ̄⟩`, each satisfying Assumption 1, with any
separating equilibria `Aᵢ`, and `θ' ∈ (0, θ̄⟩`. "Holds strictly on a positive measure of types
below `θ'`" is: the set of `θ ∈ (0, θ')` where `β̃₂(θ) > β̃₁(θ)` (or where `σ̃₂(θ) < σ̃₁(θ)`)
has positive Lebesgue (outer) measure. -/
theorem theorem_3_strict (θbar : ℝ≥0∞) (s₁ s₂ : ℝ) (B₁ B₂ D₁ D₂ : ℝ → ℝ)
    (S₁ S₂ : ℝ → ℝ≥0∞)
    (h₁ : IsMultiplicativeEnv θbar s₁ B₁ D₁ S₁) (h₂ : IsMultiplicativeEnv θbar s₂ B₂ D₂ S₂)
    (A₁ A₂ : ℝ → ℝ)
    (hA₁ : IsSeparatingEqPure θbar (fun t => s₁ * B₁ t) (mulCost D₁ S₁) A₁)
    (hA₂ : IsSeparatingEqPure θbar (fun t => s₂ * B₂ t) (mulCost D₂ S₂) A₂)
    (θ' : ℝ) (hθ' : θ' ∈ posTypes θbar)
    (hβ : ∀ θ ∈ Ioo 0 θ', benefitElasticity B₁ θ ≤ benefitElasticity B₂ θ)
    (hσ : ∀ θ ∈ Ioo 0 θ', strainElasticity S₂ θ ≤ strainElasticity S₁ θ)
    (hstrict :
      0 < volume {θ | θ ∈ Ioo 0 θ' ∧ benefitElasticity B₁ θ < benefitElasticity B₂ θ} ∨
      0 < volume {θ | θ ∈ Ioo 0 θ' ∧ strainElasticity S₂ θ < strainElasticity S₁ θ}) :
    waste (fun t => s₁ * B₁ t) (mulCost D₁ S₁) A₁ θ' <
      waste (fun t => s₂ * B₂ t) (mulCost D₂ S₂) A₂ θ' := by sorry

end WastefulSignaling
