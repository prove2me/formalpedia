-- Prove2me | Theorems.hex_95.hex_bd.Thm_WastefulSignaling_proposition_5
-- name    : WastefulSignaling.proposition_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:21:42.220931+00:00
-- url     : https://prove2.me/theorems/95bd6c6e-e96c-51ea-af01-2fc103f8fb37
-- title:
--   General costs: higher benefit and lower on-path cost elasticities raise waste
-- statement:
--   Let $(V_1,C_1)$ and $(V_2,C_2)$ satisfy Assumption 1 on the same $[0,\bar\theta\rangle$, with $C_i$ differentiable in $\theta$ and $C_{i,\theta}$ continuous, and let $A_1,A_2$ be separating equilibria. For every $\theta'\in(0,\bar\theta\rangle$: if $\tilde\beta_2\ge\tilde\beta_1$ and $\tilde\sigma_2^{A_2}\le\tilde\sigma_1^{A_1}$ on $(0,\theta')$, then $W_2(\theta')\ge W_1(\theta')$.
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
--   - encoding: C differentiable in θ with C_θ continuous → CostThetaRegular: on ℝ≥0 × (0, θ̄⟩, θ ↦ C(a,θ) differentiable within (0, θ̄⟩ and (a,θ) ↦ C_θ(a,θ) continuous; reason: Lean convention for a partial derivative on a set with a closed endpoint
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Proposition 5, p. 21 (PDF p. 22)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio
import Definitions.hex_19.hex_58.Def_WastefulSignaling_OnPathElasticity

open Set
open scoped ENNReal

namespace WastefulSignaling

/-- **Proposition 5** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3,
Proposition 5, p. 21 (PDF p. 22)). Consider two environments with benefit elasticities `β̃₁` and
`β̃₂`, separating equilibria `A₁` and `A₂`, on-path cost elasticities `σ̃₁^{A₁}` and `σ̃₂^{A₂}`, and
waste ratios `W₁` and `W₂`. For any `θ' > 0`, if `β̃₂(θ) ≥ β̃₁(θ)` and `σ̃₂^{A₂}(θ) ≤ σ̃₁^{A₁}(θ)` for
all `θ ∈ (0, θ')`, then `W₂(θ') ≥ W₁(θ')`.

**Formalization Note.** General (not necessarily multiplicative) costs: each environment
`(Vᵢ, Cᵢ)` satisfies Assumption 1 on the common type space `[0, θ̄⟩` and the Appendix C condition
`CostThetaRegular` (`C` differentiable in `θ` with `C_θ` continuous). `θ'` ranges over
`(0, θ̄⟩` (`θ' = θ̄` allowed). The hypotheses are on the open interval `(0, θ')`. -/
theorem proposition_5 (θbar : ℝ≥0∞) (V₁ V₂ : ℝ → ℝ) (C₁ C₂ : ℝ → ℝ → ℝ≥0∞)
    (h₁ : Assumption1 θbar V₁ C₁) (h₂ : Assumption1 θbar V₂ C₂)
    (hr₁ : CostThetaRegular θbar C₁) (hr₂ : CostThetaRegular θbar C₂)
    (A₁ A₂ : ℝ → ℝ) (hA₁ : IsSeparatingEqPure θbar V₁ C₁ A₁)
    (hA₂ : IsSeparatingEqPure θbar V₂ C₂ A₂)
    (θ' : ℝ) (hθ' : θ' ∈ posTypes θbar)
    (hβ : ∀ θ ∈ Ioo 0 θ', benefitElasticity V₁ θ ≤ benefitElasticity V₂ θ)
    (hσ : ∀ θ ∈ Ioo 0 θ', onPathElasticity C₂ A₂ θ ≤ onPathElasticity C₁ A₁ θ) :
    waste V₁ C₁ A₁ θ' ≤ waste V₂ C₂ A₂ θ' := by sorry

end WastefulSignaling
