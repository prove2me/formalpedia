-- Prove2me | Theorems.hex_64.hex_88.Thm_BookProof_ChapterFreeFieldBornSignRepresentation_det_flipRepresentation
-- name    : BookProof.ChapterFreeFieldBornSignRepresentation.det_flipRepresentation
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:32:52.123544+00:00
-- url     : https://prove2.me/theorems/6488caa1-72c0-4ab2-af5f-4572d8a18b84
-- title:
--   `BookProof.ChapterFreeFieldBornSignRepresentation.det_flipRepresentation` (b : Multiplicative (Fin n → Bool)) : Matrix.det (flipRepresentation n b : Matrix (Fin n) (Fin n) ℝ) = (-1
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornSignRepresentation`.
--
--   `BookProof.ChapterFreeFieldBornSignRepresentation.det_flipRepresentation` (b : Multiplicative (Fin n → Bool)) : Matrix.det (flipRepresentation n b : Matrix (Fin n) (Fin n) ℝ) = (-1 : ℝ) ^ flipCount b.toAdd
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornSignRepresentation.det_flipRepresentation`.

-- Generated from ChapterFreeFieldBornSignRepresentation.lean — theorem BookProof.ChapterFreeFieldBornSignRepresentation.det_flipRepresentation
import Definitions.hex_d0.hex_a1.Def_ChapterFreeFieldBornSignAction
import Definitions.hex_d2.hex_39.Def_ChapterFreeFieldBornSignHom
import Definitions.hex_5b.hex_b3.Def_ChapterFreeFieldBornSignMatrix
import Definitions.hex_19.hex_3d.Def_ChapterFreeFieldBornSignOrientation
import Definitions.hex_24.hex_45.Def_ChapterFreeFieldBornSignOrientationSubgroup
import Mathlib
import Definitions.hex_d6.hex_4f.Def_ChapterFreeFieldBornSignRepresentation
open BookProof.ChapterFreeFieldBornSignRepresentation


open BookProof.ChapterFreeFieldBornSignAction
open BookProof.ChapterFreeFieldBornSignHom
open BookProof.ChapterFreeFieldBornSignMatrix
open BookProof.ChapterFreeFieldBornSignOrientation
open BookProof.ChapterFreeFieldBornSignOrientationSubgroup


variable {n : ℕ}

theorem BookProof.ChapterFreeFieldBornSignRepresentation.det_flipRepresentation (b : Multiplicative (Fin n → Bool)) :
    Matrix.det (flipRepresentation n b : Matrix (Fin n) (Fin n) ℝ) =
      (-1 : ℝ) ^ flipCount b.toAdd := by sorry
