-- Prove2me | Theorems.hex_5b.hex_6d.Thm_BookProof_ChapterA3o_projAnti_diagGen_comm
-- name    : BookProof.ChapterA3o.projAnti_diagGen_comm
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T00:34:26.866067+00:00
-- url     : https://prove2.me/theorems/5b6da5e0-3b61-4226-9985-777079771c08
-- title:
--   `BookProof.ChapterA3o.projAnti_diagGen_comm` {N : ℕ} (A : Matrix (Fin 4) (Fin 4) ℂ) : projAnti N * diagGen A = diagGen A * projAnti N
-- statement:
--   Prove the following Lean 4 theorem from `ChapterA3o`.
--
--   `BookProof.ChapterA3o.projAnti_diagGen_comm` {N : ℕ} (A : Matrix (Fin 4) (Fin 4) ℂ) : projAnti N * diagGen A = diagGen A * projAnti N
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterA3o.projAnti_diagGen_comm`.

-- Generated from ChapterA3o.lean — theorem BookProof.ChapterA3o.projAnti_diagGen_comm
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_51.hex_6a.Def_ChapterA3j
import Mathlib
import Definitions.hex_9f.hex_04.Def_ChapterA3o
import Definitions.hex_8c.hex_7a.Def_ChapterA3n
open BookProof.ChapterA3n
open BookProof.ChapterA3o


open Matrix
open scoped BigOperators


open BookProof.ChapterA3 BookProof.ChapterA3j BookProof.ChapterA3n

theorem BookProof.ChapterA3o.projAnti_diagGen_comm {N : ℕ} (A : Matrix (Fin 4) (Fin 4) ℂ) :
    projAnti N * diagGen A = diagGen A * projAnti N := by sorry
