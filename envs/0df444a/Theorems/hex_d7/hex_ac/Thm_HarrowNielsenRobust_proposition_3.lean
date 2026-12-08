-- Prove2me | Theorems.hex_d7.hex_ac.Thm_HarrowNielsenRobust_proposition_3
-- name    : HarrowNielsenRobust.proposition_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:08.004583+00:00
-- url     : https://prove2.me/theorems/d7ac7faa-fb9a-5044-bc5e-3a9569c46a2c
-- title:
--   Proposition 3 — $R_r(\mathcal E)\le d_A^2d_B^2/2$; for two qubits $R_r(\mathcal E)\le R_r(\mathrm{cnot})=8$
-- statement:
--   For every trace-preserving quantum operation $\mathcal E$ on $A\otimes B$, $R_r(\mathcal E)\le d_A^2d_B^2/2$. For two qubits ($d_A=d_B=2$), $R_r(\mathrm{cnot})=8$ and $R_r(\mathcal E)\le R_r(\mathrm{cnot})$ for every trace-preserving quantum operation $\mathcal E$: the controlled-not is the most robust two-qubit gate.
--
--   Differences from the source:
--   - reading: "any quantum operation E" in Sec. V → E completely positive and trace-preserving (IsChannel E); reason: Sec. V standing convention "Suppose E and F are trace-preserving quantum operations" (p. 9); R_r(E) = R(E‖D) is defined there for such E
--   - encoding: d_A = d_B = 2 → the two-qubit system Fin 2 × Fin 2, cnot = |0⟩⟨0|⊗I + |1⟩⟨1|⊗X; reason: a two-dimensional system is ℂ^{Fin 2}
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
--   - encoding: robustness = smallest t ≥ 0 (min), +∞ if none (pp. 7, 9) → infimum in ℝ≥0∞ over t : ℝ≥0, ⊤ for the empty set; reason: the separable cone is closed, so the infimum is attained whenever finite; same values
-- source:
--   arXiv:quant-ph/0301108v1, Proposition 3, p. 9

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness
import Definitions.hex_9c.hex_be.Def_HarrowNielsenRobust_Gates

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Proposition 3, arXiv:quant-ph/0301108v1, p. 9. For every trace-preserving quantum operation `E`
on `A ⊗ B`, `R_r(E) ≤ d_A² d_B²/2`; for two qubits, `R_r(cnot) = 8` and `R_r(E) ≤ R_r(cnot)` for
every trace-preserving quantum operation `E`. -/
theorem proposition_3 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] :
    (∀ E : MatrixMap (a × b) (a × b) ℂ, IsChannel E →
      randomRob E ≤ ENNReal.ofReal ((Fintype.card a : ℝ) ^ 2 * (Fintype.card b : ℝ) ^ 2 / 2)) ∧
    randomRob (adU cnot) = 8 ∧
    ∀ E : MatrixMap (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsChannel E →
      randomRob E ≤ randomRob (adU cnot) := by sorry

end HarrowNielsenRobust
