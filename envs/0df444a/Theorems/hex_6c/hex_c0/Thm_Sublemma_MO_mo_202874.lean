-- Prove2me | Theorems.hex_6c.hex_c0.Thm_Sublemma_MO_mo_202874
-- name    : Sublemma.MO.mo_202874
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:13.393196+00:00
-- url     : https://prove2.me/theorems/6cc0d897-73be-5573-a591-87a25a7da42b
-- title:
--   Entry magnitudes under diagonal unitary multiplication
-- statement:
--   Let $U$ be a complex unitary matrix and $A,B$ diagonal unitary matrices of the same size. Then $AUB$ is unitary and $|(AUB)_{ij}|=|U_{ij}|$ for every $i,j$.
-- source:
--   https://mathoverflow.net/questions/202874

import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_202874 : ∀ (N : ℕ) (a b : Fin N → ℂ) (U : Matrix (Fin N) (Fin N) ℂ),
    U ∈ Matrix.unitaryGroup (Fin N) ℂ →
    Matrix.diagonal a ∈ Matrix.unitaryGroup (Fin N) ℂ →
    Matrix.diagonal b ∈ Matrix.unitaryGroup (Fin N) ℂ →
    (Matrix.diagonal a * U * Matrix.diagonal b ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
    ∀ i j, ‖(Matrix.diagonal a * U * Matrix.diagonal b) i j‖ = ‖U i j‖ := by sorry
end Sublemma.MO
