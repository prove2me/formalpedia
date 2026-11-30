-- Prove2me | Theorems.hex_b4.hex_f9.Thm_BookProof_ChapterA3_upsilon_mem_lorentz
-- name    : BookProof.ChapterA3.upsilon_mem_lorentz
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T17:53:45.215845+00:00
-- url     : https://prove2.me/theorems/b4f9b241-abb0-4cb3-9d3f-8d644b786403
-- title:
--   `BookProof.ChapterA3.upsilon_mem_lorentz` (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.det = 1) : Upsilon T ∈ LorentzO
-- statement:
--   Prove the following Lean 4 theorem from `ChapterA3h`.
--
--   `BookProof.ChapterA3.upsilon_mem_lorentz` (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.det = 1) : Upsilon T ∈ LorentzO
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterA3.upsilon_mem_lorentz`.

-- Generated from ChapterA3h.lean — theorem BookProof.ChapterA3.upsilon_mem_lorentz
import Mathlib
import Definitions.hex_18.hex_54.Def_ChapterA3h
import Definitions.hex_c3.hex_e8.Def_ChapterA3b
import Definitions.hex_83.hex_c9.Def_ChapterA3c
import Definitions.hex_be.hex_a5.Def_ChapterA3
open BookProof.ChapterA3


open Matrix
open scoped ComplexConjugate

theorem BookProof.ChapterA3.upsilon_mem_lorentz (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.det = 1) :
    Upsilon T ∈ LorentzO := by sorry
