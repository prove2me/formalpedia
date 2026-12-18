-- Prove2me | Theorems.hex_d1.hex_f8.Thm_IntersubjGPT_lemma_7
-- name    : IntersubjGPT.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:26.366234+00:00
-- url     : https://prove2.me/theorems/d1f8d38b-54e5-500a-b71a-75febe46f82c
-- title:
--   Lemma 7 — an n-dimensional non-classical system has an intersubjective, not completely intersubjective measurement with ≥ n + 1 outcomes
-- statement:
--   Let $S$ be a GPT system in a finite-dimensional real vector space, of dimension $n=\dim\mathrm{aff}(S)+1$ (the dimension of the space of affine functionals on $S$), and suppose $S$ is not classical. Then there is a measurement with at least $n+1$ outcomes that is intersubjective but not completely intersubjective.
--
--   **Formalization Note** A GPT system is a compact convex set $S$ in a real topological vector space, separated by effects (`GPTSystem`). Effects are functions $S\to\mathbb R$ (so two effects are equal iff they agree on every state) that are affine on $S$ and take values in $[0,1]$; they are ordered pointwise, and $1_S$ is the constant function $1$.
--
--   Differences from the source:
--   - reading: a finite-dimensional system → a GPT system whose state space lies in a finite-dimensional real normed space (its canonical topology); reason: every Hausdorff vector-space topology on a finite-dimensional space is the canonical one
--   - reading: classical (non-classical) → the state space is (is not) a simplex: the convex hull of finitely many affinely independent points; reason: p. 2: 'the state space of a classical system is given by a simplex'
--   - reading: an n-dimensional system → n = dim(vectorSpan S) + 1 = dim aff(S) + 1; reason: the proof bounds the number of linearly independent effects by n, the dimension of the space of affine functionals on S; a classical n-dimensional system is the simplex with n vertices
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Lemma 7, p. 9

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

namespace IntersubjGPT

/-- Lemma 7 (p. 9). In any `n`-dimensional non-classical system there is a measurement with
`n + 1` or more outcomes that is intersubjective but not completely intersubjective; here
`n = dim aff(S) + 1` (the dimension of the space of affine functionals on `S`). -/
theorem lemma_7 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Sys : GPTSystem E)
    (hncl : ¬ IsClassical Sys.S) :
    ∃ m : ℕ, Module.finrank ℝ (vectorSpan ℝ Sys.S) + 1 + 1 ≤ m ∧
      ∃ A : Fin m → Sys.S → ℝ, A ∈ Meas (effects Sys.S) 1 (Fin m) ∧ IsIntersubjective (effects Sys.S) 1 A ∧
        ¬ IsCompletelyIntersubjective (effects Sys.S) 1 A := by sorry

end IntersubjGPT
