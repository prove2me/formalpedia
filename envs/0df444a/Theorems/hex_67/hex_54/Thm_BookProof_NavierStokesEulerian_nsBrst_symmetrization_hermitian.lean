-- Prove2me | Theorems.hex_67.hex_54.Thm_BookProof_NavierStokesEulerian_nsBrst_symmetrization_hermitian
-- name    : BookProof.NavierStokesEulerian.nsBrst_symmetrization_hermitian
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T06:40:47.36199+00:00
-- url     : https://prove2.me/theorems/6754d1d4-62dc-4e1c-931a-7e4de60b3474
-- title:
--   `BookProof.NavierStokesEulerian.nsBrst_symmetrization_hermitian` {n : ℕ} (d : NSTruncation n) : (nsBrstCharge d + (nsBrstCharge d)ᴴ)ᴴ = nsBrstCharge d + (nsBrstCharge d)ᴴ
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesEulerian`.
--
--   `BookProof.NavierStokesEulerian.nsBrst_symmetrization_hermitian` {n : ℕ} (d : NSTruncation n) : (nsBrstCharge d + (nsBrstCharge d)ᴴ)ᴴ = nsBrstCharge d + (nsBrstCharge d)ᴴ
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesEulerian.nsBrst_symmetrization_hermitian`.

-- Generated from ChapterNavierStokesEulerian.lean — theorem BookProof.NavierStokesEulerian.nsBrst_symmetrization_hermitian
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Mathlib
import Definitions.hex_ba.hex_6e.Def_ChapterNavierStokesEulerian
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
open BookProof.NavierStokesEulerian



open BookProof.NavierStokesFlow Matrix

theorem BookProof.NavierStokesEulerian.nsBrst_symmetrization_hermitian {n : ℕ} (d : NSTruncation n) :
    (nsBrstCharge d + (nsBrstCharge d)ᴴ)ᴴ = nsBrstCharge d + (nsBrstCharge d)ᴴ := by sorry
