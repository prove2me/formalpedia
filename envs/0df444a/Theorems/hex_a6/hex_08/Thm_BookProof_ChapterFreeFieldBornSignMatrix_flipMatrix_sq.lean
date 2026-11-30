-- Prove2me | Theorems.hex_a6.hex_08.Thm_BookProof_ChapterFreeFieldBornSignMatrix_flipMatrix_sq
-- name    : BookProof.ChapterFreeFieldBornSignMatrix.flipMatrix_sq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T08:03:12.647631+00:00
-- url     : https://prove2.me/theorems/a608bbda-8344-4bcc-9bb5-25f21ab343a7
-- title:
--   `BookProof.ChapterFreeFieldBornSignMatrix.flipMatrix_sq` (b : Fin n → Bool) : flipMatrix b * flipMatrix b = 1
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornSignMatrix`.
--
--   `BookProof.ChapterFreeFieldBornSignMatrix.flipMatrix_sq` (b : Fin n → Bool) : flipMatrix b * flipMatrix b = 1
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornSignMatrix.flipMatrix_sq`.

-- Generated from ChapterFreeFieldBornSignMatrix.lean — theorem BookProof.ChapterFreeFieldBornSignMatrix.flipMatrix_sq
import Definitions.hex_d0.hex_a1.Def_ChapterFreeFieldBornSignAction
import Definitions.hex_d2.hex_39.Def_ChapterFreeFieldBornSignHom
import Mathlib
import Definitions.hex_5b.hex_b3.Def_ChapterFreeFieldBornSignMatrix
open BookProof.ChapterFreeFieldBornSignMatrix

variable {n : ℕ}


open BookProof.ChapterFreeFieldBornSignAction
open BookProof.ChapterFreeFieldBornSignHom

theorem BookProof.ChapterFreeFieldBornSignMatrix.flipMatrix_sq (b : Fin n → Bool) :
    flipMatrix b * flipMatrix b = 1 := by sorry
