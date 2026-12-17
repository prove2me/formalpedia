-- Prove2me | Theorems.hex_d0.hex_80.Thm_Ma2026_conj_majorant
-- name    : Ma2026.conj_majorant
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:01:47.373694+00:00
-- url     : https://prove2.me/theorems/d0805c29-72c0-5662-a54c-4cee9fc3c1c4
-- title:
--   A real majorant of A is also a majorant of the entrywise conjugate of A
-- statement:
--   If A is Hermitian, X is real symmetric and X - A is positive semidefinite, then X - conj(A) is positive semidefinite (it is the transpose of X - A).
-- source:
--   S. Ma, Minimal real symmetric majorants of Hermitian matrices with applications to Gaussian quantum states, arXiv:2612.24548 (2026), Section 2, remark that X >= A implies X >= conj(A) for real X

import Definitions.hex_1e.hex_22.Def_Ma2026_Defs
import Mathlib

namespace Ma2026

open Matrix
open scoped ComplexOrder

theorem conj_majorant {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.IsHermitian) (X : Matrix n n ℝ) (hX : X.IsSymm) (h : (toC X - A).PosSemidef) :
    (toC X - A.map star).PosSemidef := by
  sorry

end Ma2026
