-- Prove2me | Theorems.hex_50.hex_89.Thm_IntersubjGPT_observation_i_tomography
-- name    : IntersubjGPT.observation_i_tomography
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:24.651874+00:00
-- url     : https://prove2.me/theorems/5089d681-31e7-54f0-bbf3-d00f2a980fd3
-- title:
--   Statement (i), p. 4 — completely intersubjective measurements are tomographically complete
-- statement:
--   Let $S$ be a GPT system. For any two states $s_1\ne s_2$ there are a completely intersubjective measurement $A=(a_x)_{x\in X}$ and an outcome $x$ with $a_x(s_1)\ne a_x(s_2)$. In other words, the set of all completely intersubjective measurements is tomographically complete.
--
--   **Formalization Note** A GPT system is a compact convex set $S$ in a real topological vector space, separated by effects (`GPTSystem`). Effects are functions $S\to\mathbb R$ (so two effects are equal iff they agree on every state) that are affine on $S$ and take values in $[0,1]$; they are ordered pointwise, and $1_S$ is the constant function $1$.
--
--   Differences from the source:
--   - encoding: measurements with any finite outcome set → outcome sets Fin m, m ∈ ℕ; reason: every finite outcome set is in bijection with some Fin m, and the properties involved are invariant under relabelling
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, statement (i), p. 4

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

namespace IntersubjGPT

/-- Statement (i), p. 4. The set of all completely intersubjective measurements is tomographically
complete: any two distinct states are separated by some outcome of some completely
intersubjective measurement. -/
theorem observation_i_tomography {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E) :
    ∀ s₁ s₂ : Sys.S, s₁ ≠ s₂ →
      ∃ (m : ℕ) (A : Fin m → Sys.S → ℝ), A ∈ Meas (effects Sys.S) 1 (Fin m) ∧
        IsCompletelyIntersubjective (effects Sys.S) 1 A ∧ ∃ x, A x s₁ ≠ A x s₂ := by sorry

end IntersubjGPT
