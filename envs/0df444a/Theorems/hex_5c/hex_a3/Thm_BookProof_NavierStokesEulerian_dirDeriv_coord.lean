-- Prove2me | Theorems.hex_5c.hex_a3.Thm_BookProof_NavierStokesEulerian_dirDeriv_coord
-- name    : BookProof.NavierStokesEulerian.dirDeriv_coord
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T06:40:38.215287+00:00
-- url     : https://prove2.me/theorems/5ca30c41-8c4d-4674-9867-2e11e6c312ea
-- title:
--   `BookProof.NavierStokesEulerian.dirDeriv_coord` (k j : Fin 3) (x : Fin 3 → ℝ) : dirDeriv (fun y => y k) j x = if k = j then 1 else 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesEulerian`.
--
--   `BookProof.NavierStokesEulerian.dirDeriv_coord` (k j : Fin 3) (x : Fin 3 → ℝ) : dirDeriv (fun y => y k) j x = if k = j then 1 else 0
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesEulerian.dirDeriv_coord`.

-- Generated from ChapterNavierStokesEulerian.lean — theorem BookProof.NavierStokesEulerian.dirDeriv_coord
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Mathlib
import Definitions.hex_ba.hex_6e.Def_ChapterNavierStokesEulerian
open BookProof.NavierStokesEulerian



open BookProof.NavierStokesFlow Matrix

theorem BookProof.NavierStokesEulerian.dirDeriv_coord (k j : Fin 3) (x : Fin 3 → ℝ) :
    dirDeriv (fun y => y k) j x = if k = j then 1 else 0 := by sorry
