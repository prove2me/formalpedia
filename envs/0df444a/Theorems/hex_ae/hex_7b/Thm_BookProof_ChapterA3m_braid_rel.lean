-- Prove2me | Theorems.hex_ae.hex_7b.Thm_BookProof_ChapterA3m_braid_rel
-- name    : BookProof.ChapterA3m.braid_rel
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T18:05:56.143246+00:00
-- url     : https://prove2.me/theorems/ae7ba611-a79c-4515-854d-94c617a6660e
-- title:
--   `BookProof.ChapterA3m.braid_rel` : swap12 * swap23 * swap12 = swap23 * swap12 * swap23
-- statement:
--   Prove the following Lean 4 theorem from `ChapterA3m`.
--
--   `BookProof.ChapterA3m.braid_rel` : swap12 * swap23 * swap12 = swap23 * swap12 * swap23
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterA3m.braid_rel`.

-- Generated from ChapterA3m.lean — theorem BookProof.ChapterA3m.braid_rel
import Definitions.hex_be.hex_a5.Def_ChapterA3
import Definitions.hex_51.hex_6a.Def_ChapterA3j
import Definitions.hex_10.hex_62.Def_ChapterA3k
import Definitions.hex_35.hex_53.Def_ChapterA3l
import Mathlib
import Definitions.hex_c6.hex_18.Def_ChapterA3m
open BookProof.ChapterA3m


open Matrix
open scoped Kronecker


open BookProof.ChapterA3 BookProof.ChapterA3j BookProof.ChapterA3k BookProof.ChapterA3l

theorem BookProof.ChapterA3m.braid_rel : swap12 * swap23 * swap12 = swap23 * swap12 * swap23 := by sorry
