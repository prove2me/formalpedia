-- Prove2me | Theorems.hex_54.hex_be.Thm_BookProof_ChapterFreeFieldBornSignHom_flipVec_mul_self
-- name    : BookProof.ChapterFreeFieldBornSignHom.flipVec_mul_self
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-05T07:43:04.617999+00:00
-- url     : https://prove2.me/theorems/54be4ba4-56b8-4688-b5bf-d7791385ab78
-- title:
--   `BookProof.ChapterFreeFieldBornSignHom.flipVec_mul_self` (b : Fin n → Bool) : flipVec b * flipVec b = (1 : Fin n → ℝ)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFreeFieldBornSignHom`.
--
--   `BookProof.ChapterFreeFieldBornSignHom.flipVec_mul_self` (b : Fin n → Bool) : flipVec b * flipVec b = (1 : Fin n → ℝ)
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterFreeFieldBornSignHom.flipVec_mul_self`.

-- Generated from ChapterFreeFieldBornSignHom.lean — theorem BookProof.ChapterFreeFieldBornSignHom.flipVec_mul_self
import Definitions.hex_b6.hex_03.Def_ChapterFreeFieldBorn
import Definitions.hex_3c.hex_9f.Def_ChapterFreeFieldBornSignGauge
import Definitions.hex_d0.hex_a1.Def_ChapterFreeFieldBornSignAction
import Mathlib
import Definitions.hex_d2.hex_39.Def_ChapterFreeFieldBornSignHom
open BookProof.ChapterFreeFieldBornSignHom

variable {n : ℕ}


open MeasureTheory
open BookProof.ChapterFreeFieldBorn
open BookProof.ChapterFreeFieldBornSignGauge
open BookProof.ChapterFreeFieldBornSignAction

theorem BookProof.ChapterFreeFieldBornSignHom.flipVec_mul_self (b : Fin n → Bool) :
    flipVec b * flipVec b = (1 : Fin n → ℝ) := by sorry
