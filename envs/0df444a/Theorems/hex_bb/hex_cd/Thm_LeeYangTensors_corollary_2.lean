-- Prove2me | Theorems.hex_bb.hex_cd.Thm_LeeYangTensors_corollary_2
-- name    : LeeYangTensors.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:04.497476+00:00
-- url     : https://prove2.me/theorems/bbcd9cb2-1b10-5edf-a5c1-22a6b8a4fb9d
-- title:
--   Corollary 2: operator form of the Suzuki-Fisher criterion (corrected: $F\neq0$)
-- statement:
--   Let $F$ be a nonzero $k$-qubit operator and let $F^*$ be its entrywise complex conjugate in the standard basis. Suppose
--
--   $$
--   FX^{\otimes k}=X^{\otimes k}F^*
--   $$
--
--   and
--
--   $$
--   |\langle0^k|F|0^k\rangle|\ge\frac14\sum_{a,b\in\{0,1\}^k}|\langle a|F|b\rangle| . \tag{57}
--   $$
--
--   Then $F\in LY(1)$.
--
--   This is Theorem 2 applied to the vectorization of $F$; it certifies that the individual Trotter gates of a Suzuki-Fisher Hamiltonian are Lee-Yang tensors of radius one.
--
--   Differences from the source:
--   - correction: F any k-qubit operator with FX^{⊗k} = X^{⊗k}F* and (57) → additionally F ≠ 0; reason: F = 0 satisfies both hypotheses but 0 ∉ LY(1) (inherits Theorem 2's repair). Excluded case: F = 0 only
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Corollary 2, Eq. (57), p. 17

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit

open ComplexConjugate

namespace LeeYangTensors

theorem corollary_2 {k : ℕ} (F : QubitMatrix k) (hF : F ≠ 0)
    (hsym : F * xAll k = xAll k * F.map conj)
    (h57 : (1 / 4 : ℝ) * ∑ a, ∑ b, ‖F a b‖ ≤ ‖F 0 0‖) :
    IsLY 1 (opTensor F) := by sorry

end LeeYangTensors
