-- Prove2me | Theorems.hex_9a.hex_6f.Thm_IntersubjGPT_theorem_3
-- name    : IntersubjGPT.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:12.873794+00:00
-- url     : https://prove2.me/theorems/9a6f62f2-eb7f-5c31-96f7-40b64820db97
-- title:
--   Theorem 3 — a POVM is a PVM iff it is completely intersubjective
-- statement:
--   Let $H$ be a complex Hilbert space (of any dimension) and $A=(a_x)_{x\in X}$ a POVM. Then $A$ is a PVM (every $a_x$ is an orthogonal projection) if and only if $A$ is completely intersubjective (every coarse-graining of $A$ is intersubjective).
--
--   Complete intersubjectivity is therefore an operational characterization of projective measurements.
--
--   **Formalization Note** Quantum effects are bounded operators $0\le b\le 1$ on a complex Hilbert space $H$ in the Loewner order (`qEffects H`); a POVM is a finite family of effects summing to the identity, a PVM a POVM whose elements are orthogonal projections.
--
--   Differences from the source:
--   - generalization: a POVM (Hilbert space dimension not fixed in the main text) → a POVM on an arbitrary complex Hilbert space; reason: the paper's argument (an effect is sharp iff it is a projection) is dimension-free; the finite-dimensional statement is the special case
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Theorem 3, p. 3

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum

namespace IntersubjGPT

/-- Theorem 3 (p. 3). On a complex Hilbert space of any dimension, a POVM is a PVM if and only
if it is completely intersubjective. -/
theorem theorem_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type*} [Fintype X] (A : X → H →L[ℂ] H) (hA : IsPOVM A) :
    IsPVM A ↔ IsCompletelyIntersubjective (qEffects H) 1 A := by sorry

end IntersubjGPT
