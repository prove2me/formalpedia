-- Prove2me | Theorems.hex_55.hex_f4.Thm_BookProof_NavierStokesEulerian_nsBrst_not_hermitian
-- name    : BookProof.NavierStokesEulerian.nsBrst_not_hermitian
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T06:40:13.103977+00:00
-- url     : https://prove2.me/theorems/55f46e1d-a6d1-4720-acdb-5c0b9fca1c39
-- title:
--   `BookProof.NavierStokesEulerian.nsBrst_not_hermitian` {n : ℕ} (d : NSTruncation n) (h : nsDivergence d ≠ 0) : (nsBrstCharge d)ᴴ ≠ nsBrstCharge d
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesEulerian`.
--
--   `BookProof.NavierStokesEulerian.nsBrst_not_hermitian` {n : ℕ} (d : NSTruncation n) (h : nsDivergence d ≠ 0) : (nsBrstCharge d)ᴴ ≠ nsBrstCharge d
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesEulerian.nsBrst_not_hermitian`.

-- Generated from ChapterNavierStokesEulerian.lean — theorem BookProof.NavierStokesEulerian.nsBrst_not_hermitian
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Mathlib
import Definitions.hex_ba.hex_6e.Def_ChapterNavierStokesEulerian
import Definitions.hex_c4.hex_8b.Def_ChapterGhostField
import Definitions.hex_dd.hex_bd.Def_ChapterNavierStokesFlow
open BookProof.GhostField
open BookProof.NavierStokesEulerian



open BookProof.NavierStokesFlow Matrix
open BookProof.NavierStokesFlow

theorem BookProof.NavierStokesEulerian.nsBrst_not_hermitian {n : ℕ} (d : NSTruncation n) (h : nsDivergence d ≠ 0) :
    (nsBrstCharge d)ᴴ ≠ nsBrstCharge d := by sorry
