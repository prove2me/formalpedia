-- Prove2me | Theorems.hex_62.hex_94.Thm_BookProof_ChapterA3k_projLL_spinGenDiag_comm
-- name    : BookProof.ChapterA3k.projLL_spinGenDiag_comm
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-06T13:31:11.978981+00:00
-- url     : https://prove2.me/theorems/6294bd01-eab8-4224-bc05-beb8e1c913c9
-- title:
--   `BookProof.ChapterA3k.projLL_spinGenDiag_comm` (μ ν : Fin 4) : projLL * spinGenDiag μ ν = spinGenDiag μ ν * projLL
-- statement:
--   Prove the following Lean 4 theorem from `ChapterA3k`.
--
--   `BookProof.ChapterA3k.projLL_spinGenDiag_comm` (μ ν : Fin 4) : projLL * spinGenDiag μ ν = spinGenDiag μ ν * projLL
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterA3k.projLL_spinGenDiag_comm`.

-- Generated from ChapterA3k.lean — theorem BookProof.ChapterA3k.projLL_spinGenDiag_comm
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Mathlib
import Definitions.hex_10.hex_62.Def_ChapterA3k
import Definitions.hex_51.hex_6a.Def_ChapterA3j
open BookProof.ChapterA3j
open BookProof.ChapterA3k


open Matrix
open scoped Kronecker


open BookProof.ChapterA3 BookProof.ChapterA3j

theorem BookProof.ChapterA3k.projLL_spinGenDiag_comm (μ ν : Fin 4) :
    projLL * spinGenDiag μ ν = spinGenDiag μ ν * projLL := by sorry
