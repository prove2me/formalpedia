-- Prove2me | Theorems.hex_5b.hex_95.Thm_WastefulSignaling_separating_equilibrium_exists_unique
-- name    : WastefulSignaling.separating_equilibrium_exists_unique
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:22:30.922586+00:00
-- url     : https://prove2.me/theorems/5b958cc2-5b2a-5fac-8cde-88f22c33ad62
-- title:
--   Existence and uniqueness of the separating equilibrium
-- statement:
--   Under Assumption 1, the boundary-value problem (1) with $A(0)=0$ has a solution $A$ (continuous on $\Theta$, $A\ge0$, $A'(\theta)=V'(\theta)/C_a(A(\theta),\theta)$ on $(0,\bar\theta)$), any other solution agrees with it on $\Theta$, $A$ is a separating equilibrium, and every separating equilibrium (mixed or pure) plays $\delta_{A(\theta)}$ at every type $\theta\in\Theta$.
--
--   Differences from the source:
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
--   - encoding: (1): C_a(A(θ),θ) = V′(θ)/A′(θ) on (0, θ̄) → A(θ) > 0 and A′(θ) = V′(θ)/C_a(A(θ),θ) on (0, θ̄); reason: Assumption 1 defines C_a(a,θ) only for a > 0, so (1) is only meaningful where A(θ) > 0; this excludes only cases where the source's expression is undefined
--   - reading: the solution characterizes the unique separating equilibrium (up to off-path beliefs) → A is a separating equilibrium and every separating equilibrium α has α(θ) = δ_{A(θ)} on Θ; the belief map is not constrained; reason: uniqueness is of the strategy; 'up to off-path beliefs' leaves the belief map free (p. 5)
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Section 2, p. 4 (PDF p. 5), footnote 4, and p. 5 (PDF p. 6)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq

open Set MeasureTheory
open scoped ENNReal

namespace WastefulSignaling

/-- **Existence and uniqueness of the separating equilibrium** (Frankel and Kartik, How Wasteful
is Signaling?, arXiv:2601.14454v3, Section 2, p. 4 (PDF p. 5), with footnote 4 and p. 5
(PDF p. 6)). Under Assumption 1, the boundary-value differential equation (1) with `A(0) = 0`
has a unique solution `A`, and that solution characterizes the unique separating equilibrium
(uniqueness is up to the specification of off-path beliefs).

**Formalization Note.** Stated for every `θ̄ ∈ (0, ∞]` and every `(V, C)` satisfying
Assumption 1. "Unique solution" is uniqueness on `Θ` among solutions of `SolvesSeparatingODE`
(continuous `A : Θ → ℝ≥0`, `A(0) = 0`, `A' = V'/C_a(A, θ)` on `(0, θ̄)` where `C_a(A(θ), θ)` is
defined, i.e. `A(θ) > 0`). "Characterizes the unique separating equilibrium" is: `A` is a
separating equilibrium (sufficiency, Proposition 3), and every separating equilibrium, mixed or
pure, plays `δ_{A(θ)}` at every type (the belief map is left free, which is the "up to off-path
beliefs" qualification). -/
theorem separating_equilibrium_exists_unique (θbar : ℝ≥0∞) (V : ℝ → ℝ) (C : ℝ → ℝ → ℝ≥0∞)
    (hA1 : Assumption1 θbar V C) :
    ∃ A : ℝ → ℝ, SolvesSeparatingODE θbar V C A ∧
      (∀ A' : ℝ → ℝ, SolvesSeparatingODE θbar V C A' → EqOn A' A (typeSpace θbar)) ∧
      IsSeparatingEqPure θbar V C A ∧
      ∀ α : ℝ → Measure ℝ, IsSeparatingEq θbar V C α →
        ∀ θ ∈ typeSpace θbar, α θ = Measure.dirac (A θ) := by sorry

end WastefulSignaling
