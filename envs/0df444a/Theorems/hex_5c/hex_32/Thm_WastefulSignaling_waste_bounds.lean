-- Prove2me | Theorems.hex_5c.hex_32.Thm_WastefulSignaling_waste_bounds
-- name    : WastefulSignaling.waste_bounds
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:24:08.472082+00:00
-- url     : https://prove2.me/theorems/5c3218d8-79c2-5e7f-b667-5d6647ce4936
-- title:
--   Elasticity bounds give waste bounds β/(β+σ)
-- statement:
--   For every separating equilibrium of a multiplicative environment satisfying Assumption 1, and all real constants $\beta,\sigma$ with $\beta+\sigma>0$: if $\tilde\beta\le\beta$ and $\tilde\sigma\ge\sigma$ on $(0,\bar\theta)$ then $W(\theta)\le\beta/(\beta+\sigma)$ on $(0,\bar\theta\rangle$; if $\tilde\beta\ge\beta$ and $\tilde\sigma\le\sigma$ on $(0,\bar\theta)$ then $W(\theta)\ge\beta/(\beta+\sigma)$ on $(0,\bar\theta\rangle$. (The paper names the constants $\bar\beta,\underline\sigma$ in the first bound and $\underline\beta,\bar\sigma$ in the second; since both clauses hold for all constants, one pair of names suffices.)
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
--   - generalization: positive constants β̄, σ̲ (upper bound) and β̲, σ̄ (lower bound) → real β, σ with β + σ > 0, universally quantified in each clause; reason: β, σ denote elasticity constants (positive, as in Definition 2 and Example 3), so every source instance β, σ > 0 is a case of the Lean statement; Lean also admits pairs with one constant ≤ 0 and β + σ > 0 (there the bound is ≥ 1 or ≤ 0 and holds trivially). Pairs with β + σ ≤ 0 stay excluded, because the fraction is undefined at 0 and for β + σ < 0 the printed upper bound would be false (β = 1, σ = −2 gives W ≤ −1)
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Section 3.2, p. 11 (PDF p. 12)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio
import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative

open Set
open scoped ENNReal

namespace WastefulSignaling

/-- **Waste bounds** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3,
Section 3.2, p. 11 (PDF p. 12)). If there are constants `β̄` and `σ̲` such that `β̃(θ) ≤ β̄` and
`σ̃(θ) ≥ σ̲` for all `θ`, then `W(θ) ≤ β̄/(β̄ + σ̲)` for all `θ`. Symmetrically, if `β̃(θ) ≥ β̲` and
`σ̃(θ) ≤ σ̄` for all `θ`, then `W(θ) ≥ β̲/(β̲ + σ̄)` for all `θ`.

**Formalization Note.** Multiplicative costs (Section 3) and Assumption 1; `A` any separating
equilibrium. The elasticity hypotheses are on the interior `(0, θ̄)`, the conclusions on
`(0, θ̄⟩`. The constants are real with `β + σ > 0`, so that the bound `β/(β + σ)` is a defined
number (in Lean `x/0 = 0`); this includes every `β, σ > 0`. Both clauses hold for every such pair,
so the paper's two pairs of names `(β̄, σ̲)` and `(β̲, σ̄)` are both the pair `(β, σ)` here. -/
theorem waste_bounds (θbar : ℝ≥0∞) (s : ℝ) (B D : ℝ → ℝ) (S : ℝ → ℝ≥0∞)
    (henv : IsMultiplicativeEnv θbar s B D S) (A : ℝ → ℝ)
    (hA : IsSeparatingEqPure θbar (fun t => s * B t) (mulCost D S) A)
    (β σ : ℝ) (hβσ : 0 < β + σ) :
    ((∀ θ ∈ interiorTypes θbar, benefitElasticity B θ ≤ β ∧ σ ≤ strainElasticity S θ) →
      ∀ θ ∈ posTypes θbar, waste (fun t => s * B t) (mulCost D S) A θ ≤ β / (β + σ)) ∧
    ((∀ θ ∈ interiorTypes θbar, β ≤ benefitElasticity B θ ∧ strainElasticity S θ ≤ σ) →
      ∀ θ ∈ posTypes θbar, β / (β + σ) ≤ waste (fun t => s * B t) (mulCost D S) A θ) := by sorry

end WastefulSignaling
