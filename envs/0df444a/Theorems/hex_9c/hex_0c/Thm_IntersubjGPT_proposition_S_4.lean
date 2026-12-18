-- Prove2me | Theorems.hex_9c.hex_0c.Thm_IntersubjGPT_proposition_S_4
-- name    : IntersubjGPT.proposition_S_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:04.669887+00:00
-- url     : https://prove2.me/theorems/9c0c7f3b-5d2d-57fd-ae33-27ae6be719bd
-- title:
--   Proposition S.4 — in a classical system, (complete) α-intersubjectivity ⇔ α ≤ inf over pure states of max{2 max a_x(s) − 1, 0}
-- statement:
--   Let $S$ be a classical GPT system (its state space is a simplex) and $A=(a_x)_{x\in X}$ a measurement. For every $\alpha\in\mathbb R$,
--   $$A\text{ is }\alpha\text{-intersubjective}\iff\alpha\le\inf_{s\in\mathrm{ext}(S)}\max\Big\{2\max_{x\in X}a_x(s)-1,\ 0\Big\},$$
--   and the same equivalence holds for complete $\alpha$-intersubjectivity.
--
--   In classical theory there is thus no gap between the two degrees, which is half of Theorem 4.
--
--   **Formalization Note** A GPT system is a compact convex set $S$ in a real topological vector space, separated by effects (`GPTSystem`). Effects are functions $S\to\mathbb R$ (so two effects are equal iff they agree on every state) that are affine on $S$ and take values in $[0,1]$; they are ordered pointwise, and $1_S$ is the constant function $1$.
--
--   Differences from the source:
--   - encoding: α ≤ inf_{s∈ext(S)} f(s) → ∀ s ∈ ext(S), α ≤ f(s); reason: equivalent for a real infimum; it keeps the empty-index convention inf ∅ = +∞ that Lean's ⨅ would replace by 0
--   - reading: classical system → S a simplex with finitely many vertices (convex hull of an affinely independent finite family) in any real topological vector space; reason: the paper defines classical systems only as simplices; the proof's construction is on finitely many vertices
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Proposition S.4, p. 12

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

namespace IntersubjGPT

/-- Proposition S.4 (p. 12). In a classical system (the state space is a simplex), a measurement
`A` is α-intersubjective, and also completely α-intersubjective, if and only if
`α ≤ inf_{s ∈ ext(S)} max{2 max_x a_x(s) − 1, 0}`, written as `α ≤ max{2 max_x a_x(s) − 1, 0}`
for every pure state `s`. -/
theorem proposition_S_4 {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    (hcl : IsClassical Sys.S) {X : Type*} [Fintype X] (A : X → Sys.S → ℝ)
    (hA : A ∈ Meas (effects Sys.S) 1 X) (α : ℝ) :
    (IsAlphaIntersubjective (effects Sys.S) 1 α A ↔
        ∀ s : Sys.S, (s : E) ∈ Set.extremePoints ℝ Sys.S →
          α ≤ max (2 * (⨆ x, A x s) - 1) 0) ∧
      (IsCompletelyAlphaIntersubjective (effects Sys.S) 1 α A ↔
        ∀ s : Sys.S, (s : E) ∈ Set.extremePoints ℝ Sys.S →
          α ≤ max (2 * (⨆ x, A x s) - 1) 0) := by sorry

end IntersubjGPT
