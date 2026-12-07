-- Prove2me | Theorems.hex_5b.hex_e5.Thm_IntersubjGPT_theorem_S_1
-- name    : IntersubjGPT.theorem_S_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:03.001252+00:00
-- url     : https://prove2.me/theorems/5be59591-b81b-5b76-8fed-0140f7228fc5
-- title:
--   Theorem S.1 — on any Hilbert space, a POVM is intersubjective iff its supports intersect trivially
-- statement:
--   Let $H$ be a complex Hilbert space, not necessarily finite-dimensional or separable, and $A=(a_x)_{x\in X}$ a POVM ($X$ finite). Then $A$ is intersubjective if and only if
--   $$\mathrm{supp}(a_x)\cap\mathrm{supp}(a_{x'})=\{0\}\qquad\text{for all }x\ne x'\in X,$$
--   where $\mathrm{supp}(a)=\overline{\mathrm{ran}(a)}$.
--
--   This is the infinite-dimensional version of Theorem 2.
--
--   **Formalization Note** Quantum effects are bounded operators $0\le b\le 1$ on a complex Hilbert space $H$ in the Loewner order (`qEffects H`); a POVM is a finite family of effects summing to the identity, a PVM a POVM whose elements are orthogonal projections.
--
--   Differences from the source:
--   - reading: supp(a) (not defined in the paper) → the closure of the range of a; reason: the support of a positive operator, ker(a)^⊥; the proof's support projection p_supp(a) projects onto it
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Theorem S.1, p. 10

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum

namespace IntersubjGPT

/-- Theorem S.1 (p. 10). On a complex Hilbert space of any dimension, a POVM `A = (a_x)` is
intersubjective if and only if `supp(a_x) ∩ supp(a_{x'}) = {0}` for all `x ≠ x'`, where
`supp(a)` is the closure of the range of `a`. -/
theorem theorem_S_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type*} [Fintype X] (A : X → H →L[ℂ] H) (hA : IsPOVM A) :
    IsIntersubjective (qEffects H) 1 A ↔ ∀ x x', x ≠ x' → supp (A x) ⊓ supp (A x') = ⊥ := by sorry

end IntersubjGPT
