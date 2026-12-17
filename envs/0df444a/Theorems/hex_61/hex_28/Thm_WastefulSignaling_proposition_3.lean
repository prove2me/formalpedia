-- Prove2me | Theorems.hex_61.hex_28.Thm_WastefulSignaling_proposition_3
-- name    : WastefulSignaling.proposition_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:21:34.536887+00:00
-- url     : https://prove2.me/theorems/612813b1-4a6a-57c3-ba9b-b055b434bde0
-- title:
--   Sufficiency: a continuous solution of (12) with A(0) = 0 is a separating equilibrium
-- statement:
--   Under Assumption 1, a continuous $A:\Theta\to\mathbb R_{\ge0}$ with $A(0)=0$ that is differentiable on $(0,\bar\theta)$ and satisfies $A'(\theta)=V'(\theta)/C_a(A(\theta),\theta)$ there (with $A(\theta)>0$, where $C_a$ is defined) is a separating equilibrium.
--
--   Differences from the source:
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
--   - encoding: A satisfies (12) A′ = V′/C_a(A, θ) on (0, θ̄) → additionally 0 < A(θ) on (0, θ̄); reason: C_a(a,θ) is defined by Assumption 1 only for a > 0; without this a junk Lean derivative at a = 0 would let A ≡ 0 'solve' (12) (e.g. D(a) = a²); excludes only cases where (12) is undefined
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Proposition 3, p. 20 (PDF p. 21)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq

open Set
open scoped ENNReal

namespace WastefulSignaling

/-- **Proposition 3** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3,
Proposition 3, p. 20 (PDF p. 21)). A continuous function `A : Θ → ℝ≥0` that is differentiable on
`(0, θ̄)` and satisfies (12) and `A(0) = 0` constitutes a separating equilibrium.

**Formalization Note.** Under Assumption 1. Equation (12) involves `C_a(A(θ), θ)`, which
Assumption 1 defines only for `A(θ) > 0`; the hypothesis `hpos` makes the equation meaningful
(without it a junk value of the Lean derivative at `a = 0` would let `A ≡ 0` "solve" (12) when
`C_a(0+, θ) = 0`, e.g. `D(a) = a²`). -/
theorem proposition_3 (θbar : ℝ≥0∞) (V : ℝ → ℝ) (C : ℝ → ℝ → ℝ≥0∞)
    (hA1 : Assumption1 θbar V C) (A : ℝ → ℝ)
    (hcont : ContinuousOn A (typeSpace θbar)) (hnn : ∀ θ ∈ typeSpace θbar, 0 ≤ A θ)
    (hpos : ∀ θ ∈ interiorTypes θbar, 0 < A θ)
    (hode : ∀ θ ∈ interiorTypes θbar, HasDerivAt A (deriv V θ / costDerivA C (A θ) θ) θ)
    (h0 : A 0 = 0) :
    IsSeparatingEqPure θbar V C A := by sorry

end WastefulSignaling
