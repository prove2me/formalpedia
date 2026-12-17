-- Prove2me | Theorems.hex_97.hex_ca.Thm_IntersubjGPT_proposition_1
-- name    : IntersubjGPT.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:58.224399+00:00
-- url     : https://prove2.me/theorems/97caa7d7-959a-5c7e-82c5-147574bbc6e0
-- title:
--   Proposition 1 — intersubjective ⇔ sharp
-- statement:
--   In any GPT system, a (finite-outcome) measurement $A$ is intersubjective if and only if it is sharp.
--
--   Intersubjectivity (two observers performing $A$ jointly always agree) is thus the same as sharpness in Gudder's sense, which is what makes the quantum and classical characterizations computable.
--
--   **Formalization Note** A GPT system is a compact convex set $S$ in a real topological vector space, separated by effects (`GPTSystem`). Effects are functions $S\to\mathbb R$ (so two effects are equal iff they agree on every state) that are affine on $S$ and take values in $[0,1]$; they are ordered pointwise, and $1_S$ is the constant function $1$.
--
--   Differences from the source: none.
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Proposition 1, p. 3

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

namespace IntersubjGPT

/-- Proposition 1 (p. 3). A measurement is intersubjective if and only if it is sharp. -/
theorem proposition_1 {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [Fintype X] (A : X → Sys.S → ℝ) (hA : A ∈ Meas (effects Sys.S) 1 X) :
    IsIntersubjective (effects Sys.S) 1 A ↔ IsSharp (effects Sys.S) 1 A := by sorry

end IntersubjGPT
