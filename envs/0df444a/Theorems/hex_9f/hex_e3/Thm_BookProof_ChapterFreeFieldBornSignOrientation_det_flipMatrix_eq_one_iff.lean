-- Prove2me | Theorems.hex_9f.hex_e3.Thm_BookProof_ChapterFreeFieldBornSignOrientation_det_flipMatrix_eq_one_iff
-- name    : BookProof.ChapterFreeFieldBornSignOrientation.det_flipMatrix_eq_one_iff
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T08:21:27.216814+00:00
-- url     : https://prove2.me/theorems/9fe3118c-4aee-45d1-b596-159416edf35f
-- title:
--   `BookProof.ChapterFreeFieldBornSignOrientation.det_flipMatrix_eq_one_iff` (b : Fin n → Bool) : Matrix.det (flipMatrix b) = 1 ↔ Even (flipCount b)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornSignOrientation`.
--
--   `BookProof.ChapterFreeFieldBornSignOrientation.det_flipMatrix_eq_one_iff` (b : Fin n → Bool) : Matrix.det (flipMatrix b) = 1 ↔ Even (flipCount b)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornSignOrientation.det_flipMatrix_eq_one_iff`.

-- Generated from ChapterFreeFieldBornSignOrientation.lean — theorem BookProof.ChapterFreeFieldBornSignOrientation.det_flipMatrix_eq_one_iff
import Definitions.hex_d0.hex_a1.Def_ChapterFreeFieldBornSignAction
import Definitions.hex_d2.hex_39.Def_ChapterFreeFieldBornSignHom
import Definitions.hex_5b.hex_b3.Def_ChapterFreeFieldBornSignMatrix
import Mathlib
import Definitions.hex_19.hex_3d.Def_ChapterFreeFieldBornSignOrientation
open BookProof.ChapterFreeFieldBornSignOrientation

variable {n : ℕ}


open BookProof.ChapterFreeFieldBornSignAction
open BookProof.ChapterFreeFieldBornSignHom
open BookProof.ChapterFreeFieldBornSignMatrix

theorem BookProof.ChapterFreeFieldBornSignOrientation.det_flipMatrix_eq_one_iff (b : Fin n → Bool) :
    Matrix.det (flipMatrix b) = 1 ↔ Even (flipCount b) := by sorry
