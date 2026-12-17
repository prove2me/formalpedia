-- Prove2me | Theorems.hex_84.hex_20.Thm_LeeYangTensors_theorem_4
-- name    : LeeYangTensors.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:14.628307+00:00
-- url     : https://prove2.me/theorems/8420193e-f4be-5351-ac2c-90ffecd69f07
-- title:
--   Theorem 4: a Hermitian $H\in LY(r)$, $r>1$, has a simple eigenvalue of largest magnitude
-- statement:
--   Let $r>1$ and let $H$ be a Hermitian $n$-qubit operator whose $2n$-index tensor of matrix entries $\langle x|H|y\rangle$ lies in $LY(r)$. Then the eigenvalue of $H$ with largest magnitude has multiplicity $1$: there is an eigenvalue $\mu$ of $H$ such that
--
--   $$
--   \dim\ker(H-\mu I)=1\qquad\text{and}\qquad |\nu|<|\mu|\ \text{ for every other eigenvalue }\nu\neq\mu .
--   $$
--
--   In particular $\mu$ and $-\mu$ are never both eigenvalues. This is a Perron-Frobenius theorem for complex Hermitian Lee-Yang operators; applied to a Gibbs state $e^{-\beta H}$ it says that a Lee-Yang radius above one forces a non-degenerate ground state.
--
--   **Formalization Note** Multiplicity is the dimension of the eigenspace of `Matrix.toLin' H`, which equals the algebraic multiplicity for Hermitian $H$.
--
--   Differences from the source:
--   - reading: the eigenvalue with largest magnitude has multiplicity 1 → ∃ eigenvalue μ with one-dimensional eigenspace and ‖ν‖ < ‖μ‖ for every eigenvalue ν ≠ μ; reason: 'the' eigenvalue of largest magnitude presupposes uniqueness, which also excludes the pair {λ, −λ}; the proof shows the top eigenvalue of H² is simple, which gives both
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Theorem 4, p. 8 (proof pp. 8-10)

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic

open Module

namespace LeeYangTensors

theorem theorem_4 {n : ℕ} (r : ℝ) (hr : 1 < r) (H : QubitMatrix n) (hH : H.IsHermitian)
    (hLY : IsLY r (opTensor H)) :
    ∃ μ : ℂ, End.HasEigenvalue (Matrix.toLin' H) μ ∧
      finrank ℂ (End.eigenspace (Matrix.toLin' H) μ) = 1 ∧
      ∀ ν : ℂ, End.HasEigenvalue (Matrix.toLin' H) ν → ν ≠ μ → ‖ν‖ < ‖μ‖ := by sorry

end LeeYangTensors
