-- Prove2me | Theorems.hex_9f.hex_26.Thm_BookProof_ChapterA3q_projMixed_uniform_comm
-- name    : BookProof.ChapterA3q.projMixed_uniform_comm
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T00:37:17.21628+00:00
-- url     : https://prove2.me/theorems/9f26ab20-475d-4a33-95e0-bf7867d5fb76
-- title:
--   `BookProof.ChapterA3q.projMixed_uniform_comm` {N : ℕ} (A : Matrix (Fin 4) (Fin 4) ℂ) : projMixed N * uniform A = uniform A * projMixed N
-- statement:
--   Prove the following Lean 4 theorem from `ChapterA3q`.
--
--   `BookProof.ChapterA3q.projMixed_uniform_comm` {N : ℕ} (A : Matrix (Fin 4) (Fin 4) ℂ) : projMixed N * uniform A = uniform A * projMixed N
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterA3q.projMixed_uniform_comm`.

-- Generated from ChapterA3q.lean — theorem BookProof.ChapterA3q.projMixed_uniform_comm
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_51.hex_6a.Def_ChapterA3j
import Definitions.hex_f9.hex_6c.Def_ChapterA3p
import Mathlib
import Definitions.hex_06.hex_a8.Def_ChapterA3q
import Definitions.hex_35.hex_53.Def_ChapterA3l
import Definitions.hex_8c.hex_7a.Def_ChapterA3n
import Definitions.hex_9f.hex_04.Def_ChapterA3o
open BookProof.ChapterA3l
open BookProof.ChapterA3n
open BookProof.ChapterA3o
open BookProof.ChapterA3q


open Matrix
open scoped BigOperators


open BookProof.ChapterA3 BookProof.ChapterA3j BookProof.ChapterA3n BookProof.ChapterA3o
open BookProof.ChapterA3p

theorem BookProof.ChapterA3q.projMixed_uniform_comm {N : ℕ} (A : Matrix (Fin 4) (Fin 4) ℂ) :
    projMixed N * uniform A = uniform A * projMixed N := by sorry
