-- Prove2me | Theorems.hex_c9.hex_79.Thm_IntersubjGPT_quantum_inclusions
-- name    : IntersubjGPT.quantum_inclusions
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:02.894519+00:00
-- url     : https://prove2.me/theorems/c97984b6-d4e2-54fd-97bc-1e0b00e02292
-- title:
--   p. 4 — in quantum theory: elementwise sharp ⇒ completely intersubjective ⇒ extremal; both ⇔ PVM
-- statement:
--   Let $H$ be a complex Hilbert space and $A=(a_x)_{x\in X}$ a POVM.
--
--   1. If $A$ is elementwise sharp, then $A$ is completely intersubjective.
--   2. If $A$ is completely intersubjective, then $A$ is an extreme point of the convex set $M_S(X)$ of $X$-outcome POVMs.
--   3. $A$ is completely intersubjective if and only if $A$ is a PVM.
--   4. $A$ is elementwise sharp if and only if $A$ is a PVM.
--
--   In quantum theory the classes of Fig. 2(b) are thus nested as $\mathrm{ES}=\mathrm{CIS}\subseteq\mathrm{Ext}\subseteq\mathrm{IS}$.
--
--   **Formalization Note** Quantum effects are bounded operators $0\le b\le 1$ on a complex Hilbert space $H$ in the Loewner order (`qEffects H`); a POVM is a finite family of effects summing to the identity, a PVM a POVM whose elements are orthogonal projections.
--
--   Differences from the source:
--   - generalization: quantum theory (Hilbert space dimension not fixed) → a POVM on an arbitrary complex Hilbert space; reason: the implications hold in every dimension; the finite-dimensional statement is the special case
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Relationships among conditions, quantum inclusions, p. 4

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum

namespace IntersubjGPT

/-- p. 4, Relationships among conditions. In quantum theory: elementwise sharp ⇒ completely
intersubjective ⇒ extremal; complete intersubjectivity and elementwise sharpness are both
equivalent to being a PVM. -/
theorem quantum_inclusions {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Type*} [Fintype X] (A : X → H →L[ℂ] H) (hA : IsPOVM A) :
    (IsElementwiseSharp (qEffects H) 1 A → IsCompletelyIntersubjective (qEffects H) 1 A) ∧
      (IsCompletelyIntersubjective (qEffects H) 1 A →
        A ∈ Set.extremePoints ℝ (Meas (qEffects H) 1 X)) ∧
      (IsCompletelyIntersubjective (qEffects H) 1 A ↔ IsPVM A) ∧
      (IsElementwiseSharp (qEffects H) 1 A ↔ IsPVM A) := by sorry

end IntersubjGPT
