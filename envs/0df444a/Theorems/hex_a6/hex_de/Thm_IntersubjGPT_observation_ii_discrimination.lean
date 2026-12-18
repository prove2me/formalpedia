-- Prove2me | Theorems.hex_a6.hex_de.Thm_IntersubjGPT_observation_ii_discrimination
-- name    : IntersubjGPT.observation_ii_discrimination
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:27.05978+00:00
-- url     : https://prove2.me/theorems/a6ded678-ec57-5248-8e80-c30aa7aa0437
-- title:
--   Statement (ii), p. 4 — some intersubjective measurement is optimal for state discrimination
-- statement:
--   Let $S$ be a GPT system and $(s_x,p_x)_{x\in X}$ a finite ensemble of states ($p_x\ge0$, $\sum_xp_x=1$). There is an intersubjective measurement $A\in M_S(X)$ that maximizes the success probability:
--   $$\sum_xp_x\,a_x(s_x)\ \ge\ \sum_xp_x\,b_x(s_x)\qquad\text{for every }B\in M_S(X).$$
--
--   **Formalization Note** A GPT system is a compact convex set $S$ in a real topological vector space, separated by effects (`GPTSystem`). Effects are functions $S\to\mathbb R$ (so two effects are equal iff they agree on every state) that are affine on $S$ and take values in $[0,1]$; they are ordered pointwise, and $1_S$ is the constant function $1$.
--
--   Differences from the source: none.
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, statement (ii), p. 4

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

namespace IntersubjGPT

/-- Statement (ii), p. 4. For every finite ensemble `(s_x, p_x)_{x ∈ X}` of states there is an
intersubjective measurement `A ∈ M_S(X)` maximizing the success probability `Σ_x p_x a_x(s_x)`
over all of `M_S(X)`. -/
theorem observation_ii_discrimination {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [Fintype X] (s : X → Sys.S) (p : X → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) :
    ∃ A ∈ Meas (effects Sys.S) 1 X, IsIntersubjective (effects Sys.S) 1 A ∧
      ∀ B ∈ Meas (effects Sys.S) 1 X, successProb B s p ≤ successProb A s p := by sorry

end IntersubjGPT
