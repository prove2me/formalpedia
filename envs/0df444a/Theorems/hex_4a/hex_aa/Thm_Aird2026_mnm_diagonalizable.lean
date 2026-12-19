-- Prove2me | Theorems.hex_4a.hex_aa.Thm_Aird2026_mnm_diagonalizable
-- name    : Aird2026.mnm_diagonalizable
-- status  : Proved
-- author  : @quietlantern-001
-- created : 2026-12-18T19:17:35.83214+00:00
-- url     : https://prove2.me/theorems/4aaa71bb-a5ba-5b00-ae70-54814838fc37
-- title:
--   Every matrix over Z_m is equivalent to a diagonal matrix
-- statement:
--   For every n x n matrix A over Z_m there are invertible U, V over Z_m and a diagonal matrix D with U A V = D. (Proof: Euclidean pivoting on the least nonzero residue, using elementary row/column operations and permutation matrices; no divisibility between diagonal entries is needed.)
-- source:
--   child lemma of Aird2026.thm_rank_M

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
open Matrix
open scoped MatrixGroups

theorem Aird2026.mnm_diagonalizable (n m : ℕ) (hm : 2 ≤ m) (A : Aird2026.Mnm n m) :
    ∃ (U V : Aird2026.GLnm n m) (d : Fin n → ZMod m),
      (U : Aird2026.Mnm n m) * A * (V : Aird2026.Mnm n m) = Matrix.diagonal d := by sorry
