-- Prove2me | Theorems.hex_66.hex_c2.Thm_WastefulSignaling_proposition_2
-- name    : WastefulSignaling.proposition_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:21:19.581795+00:00
-- url     : https://prove2.me/theorems/66c299e5-c952-51e5-9242-2e8d90f073b3
-- title:
--   Every separating equilibrium is pure, continuous, strictly increasing and solves (12)
-- statement:
--   Under Assumption 1, for every separating equilibrium $\alpha$ there is $A:\Theta\to\mathbb R_{\ge0}$ with $\alpha(\theta)=\delta_{A(\theta)}$ for all $\theta\in\Theta$; $A$ is continuous and strictly increasing on $[0,\bar\theta\rangle$, $A(0)=0$, and on $(0,\bar\theta)$ it is differentiable with $A'(\theta)=V'(\theta)/C_a(A(\theta),\theta)$ (12).
--
--   Differences from the source:
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
--   - encoding: mixed strategy α : Θ → Δ(ℝ≥0) measurable; belief map θ̂ : ℝ≥0 → Θ measurable → α : ℝ → Measure ℝ, probability and carried by [0,∞) on Θ, measurable on the subtype Θ; θ̂ : ℝ → ℝ measurable with values in Θ on a ≥ 0; reason: Lean convention; values outside Θ and at negative actions are irrelevant
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Proposition 2, p. 19 (PDF p. 20)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq

open Set MeasureTheory
open scoped ENNReal

namespace WastefulSignaling

/-- **Proposition 2** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3,
Proposition 2, p. 19 (PDF p. 20)). Any separating equilibrium is a pure-strategy equilibrium.
Moreover, its strategy `A : Θ → ℝ≥0` is continuous and strictly increasing on `[0, θ̄⟩`,
differentiable on `(0, θ̄)`, and satisfies `A'(θ) = V'(θ)/C_a(A(θ), θ)` for `θ ∈ (0, θ̄)` (12),
with boundary condition `A(0) = 0`.

**Formalization Note.** Under Assumption 1 (the paper's standing assumption; p. 19 notes that a
weaker set suffices). "Pure" is: there is `A` with `α(θ) = δ_{A(θ)}` for every `θ ∈ Θ`.
`HasDerivAt A (V'(θ)/C_a(A(θ), θ)) θ` states both differentiability and (12). -/
theorem proposition_2 (θbar : ℝ≥0∞) (V : ℝ → ℝ) (C : ℝ → ℝ → ℝ≥0∞)
    (hA1 : Assumption1 θbar V C) (α : ℝ → Measure ℝ) (hα : IsSeparatingEq θbar V C α) :
    ∃ A : ℝ → ℝ, (∀ θ ∈ typeSpace θbar, α θ = Measure.dirac (A θ)) ∧
      ContinuousOn A (typeSpace θbar) ∧ StrictMonoOn A (typeSpace θbar) ∧ A 0 = 0 ∧
      ∀ θ ∈ interiorTypes θbar, HasDerivAt A (deriv V θ / costDerivA C (A θ) θ) θ := by sorry

end WastefulSignaling
