-- Prove2me | Theorems.hex_88.hex_24.Thm_IntersubjGPT_example_1
-- name    : IntersubjGPT.example_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:31.55526+00:00
-- url     : https://prove2.me/theorems/88248b8e-4017-57f1-8c99-dc1c902528cf
-- title:
--   Example 1 — the qubit trine POVM is an extreme point of M_S(3) but not a PVM
-- statement:
--   On the qubit, with $|\phi_\pm\rangle=\tfrac12|0\rangle\pm\tfrac{\sqrt3}{2}|1\rangle$, the POVM
--   $$A=\Big(\tfrac23|0\rangle\langle0|,\ \tfrac23|\phi_+\rangle\langle\phi_+|,\ \tfrac23|\phi_-\rangle\langle\phi_-|\Big)$$
--   is a POVM, is an extreme point of the convex set $M_S(3)$ of three-outcome qubit POVMs, and is not a PVM.
--
--   **Formalization Note** Quantum effects are bounded operators $0\le b\le 1$ on a complex Hilbert space $H$ in the Loewner order (`qEffects H`); a POVM is a finite family of effects summing to the identity, a PVM a POVM whose elements are orthogonal projections.
--
--   Differences from the source: none.
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, Example 1, p. 8

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_3e.hex_1b.Def_IntersubjGPT_Quantum

namespace IntersubjGPT

/-- Example 1 (p. 8). On a qubit, with `|ϕ±⟩ = ½|0⟩ ± (√3/2)|1⟩`, the POVM
`A = (⅔|0⟩⟨0|, ⅔|ϕ+⟩⟨ϕ+|, ⅔|ϕ−⟩⟨ϕ−|)` is an extreme point of `M_S(3)` but not a PVM. -/
theorem example_1 :
    let A : Fin 3 → Qubit →L[ℂ] Qubit :=
      ![((2 / 3 : ℝ) : ℂ) • ketBra ket0, ((2 / 3 : ℝ) : ℂ) • ketBra ketPhiPlus,
        ((2 / 3 : ℝ) : ℂ) • ketBra ketPhiMinus]
    IsPOVM A ∧ A ∈ Set.extremePoints ℝ (Meas (qEffects Qubit) 1 (Fin 3)) ∧ ¬ IsPVM A := by sorry

end IntersubjGPT
