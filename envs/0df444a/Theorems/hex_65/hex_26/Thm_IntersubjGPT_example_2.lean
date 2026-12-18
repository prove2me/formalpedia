-- Prove2me | Theorems.hex_65.hex_26.Thm_IntersubjGPT_example_2
-- name    : IntersubjGPT.example_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:45.290333+00:00
-- url     : https://prove2.me/theorems/6526e5a3-3c43-5db1-ba34-fd7953cdd4c6
-- title:
--   Example 2 — ½(|0⟩⟨0|, |1⟩⟨1|, 0, 0) + ½(0, 0, |+⟩⟨+|, |−⟩⟨−|) is intersubjective but not extremal
-- statement:
--   On the qubit let $B=(|0\rangle\langle0|,|1\rangle\langle1|,0,0)$, $C=(0,0,|+\rangle\langle+|,|-\rangle\langle-|)$ and $A=\tfrac12B+\tfrac12C$. Then $A$ is a POVM, is intersubjective, and is not an extreme point of the set of four-outcome qubit POVMs.
--
--   **Formalization Note** Quantum effects are bounded operators $0\le b\le 1$ on a complex Hilbert space $H$ in the Loewner order (`qEffects H`); a POVM is a finite family of effects summing to the identity, a PVM a POVM whose elements are orthogonal projections.
--
--   Differences from the source: none.
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Example 2, p. 8

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum

namespace IntersubjGPT

/-- Example 2 (p. 8). On a qubit, the mixture `A = ½B + ½C` of `B = (|0⟩⟨0|, |1⟩⟨1|, 0, 0)` and
`C = (0, 0, |+⟩⟨+|, |−⟩⟨−|)` is intersubjective but not extremal. -/
theorem example_2 :
    let B : Fin 4 → Qubit →L[ℂ] Qubit := ![ketBra ket0, ketBra ket1, 0, 0]
    let C : Fin 4 → Qubit →L[ℂ] Qubit := ![0, 0, ketBra ketPlus, ketBra ketMinus]
    let A := mixture (1 / 2) B C
    IsPOVM A ∧ IsIntersubjective (qEffects Qubit) 1 A ∧
      A ∉ Set.extremePoints ℝ (Meas (qEffects Qubit) 1 (Fin 4)) := by sorry

end IntersubjGPT
