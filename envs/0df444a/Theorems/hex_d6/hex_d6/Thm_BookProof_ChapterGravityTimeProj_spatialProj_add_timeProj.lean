-- Prove2me | Theorems.hex_d6.hex_d6.Thm_BookProof_ChapterGravityTimeProj_spatialProj_add_timeProj
-- name    : BookProof.ChapterGravityTimeProj.spatialProj_add_timeProj
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-09T11:51:26.941699+00:00
-- url     : https://prove2.me/theorems/d6d692a2-fd3d-426e-aecb-8b1b3d70cbfd
-- title:
--   `BookProof.ChapterGravityTimeProj.spatialProj_add_timeProj` (v : Fin 4 → ℝ) : spatialProj v + timeProj v = 1
-- statement:
--   Prove the following Lean 4 theorem from `ChapterGravityTimeProj`.
--
--   `BookProof.ChapterGravityTimeProj.spatialProj_add_timeProj` (v : Fin 4 → ℝ) : spatialProj v + timeProj v = 1
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterGravityTimeProj.spatialProj_add_timeProj`.

-- Generated from ChapterGravityTimeProj.lean — theorem BookProof.ChapterGravityTimeProj.spatialProj_add_timeProj
import Mathlib
import Definitions.hex_8c.hex_c4.Def_ChapterGravityTimeProj
import Definitions.hex_2d.hex_94.Def_ChapterGravityProjector
open BookProof.ChapterGravityProjector
open BookProof.ChapterGravityTimeProj



open Matrix
open scoped BigOperators
open BookProof.ChapterGravityProjector

theorem BookProof.ChapterGravityTimeProj.spatialProj_add_timeProj (v : Fin 4 → ℝ) :
    spatialProj v + timeProj v = 1 := by sorry
