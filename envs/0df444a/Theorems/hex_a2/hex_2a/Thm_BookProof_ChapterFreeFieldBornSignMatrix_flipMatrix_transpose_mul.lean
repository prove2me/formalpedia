-- Prove2me | Theorems.hex_a2.hex_2a.Thm_BookProof_ChapterFreeFieldBornSignMatrix_flipMatrix_transpose_mul
-- name    : BookProof.ChapterFreeFieldBornSignMatrix.flipMatrix_transpose_mul
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T08:03:53.466853+00:00
-- url     : https://prove2.me/theorems/a22a03b3-34a0-4471-ba01-bf3b1229c1cf
-- title:
--   `BookProof.ChapterFreeFieldBornSignMatrix.flipMatrix_transpose_mul` (b : Fin n → Bool) : Matrix.transpose (flipMatrix b) * flipMatrix b = 1
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornSignMatrix`.
--
--   `BookProof.ChapterFreeFieldBornSignMatrix.flipMatrix_transpose_mul` (b : Fin n → Bool) : Matrix.transpose (flipMatrix b) * flipMatrix b = 1
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornSignMatrix.flipMatrix_transpose_mul`.

-- Generated from ChapterFreeFieldBornSignMatrix.lean — theorem BookProof.ChapterFreeFieldBornSignMatrix.flipMatrix_transpose_mul
import Definitions.hex_d0.hex_a1.Def_ChapterFreeFieldBornSignAction
import Definitions.hex_d2.hex_39.Def_ChapterFreeFieldBornSignHom
import Mathlib
import Definitions.hex_5b.hex_b3.Def_ChapterFreeFieldBornSignMatrix
open BookProof.ChapterFreeFieldBornSignMatrix

variable {n : ℕ}


open BookProof.ChapterFreeFieldBornSignAction
open BookProof.ChapterFreeFieldBornSignHom

theorem BookProof.ChapterFreeFieldBornSignMatrix.flipMatrix_transpose_mul (b : Fin n → Bool) :
    Matrix.transpose (flipMatrix b) * flipMatrix b = 1 := by sorry
