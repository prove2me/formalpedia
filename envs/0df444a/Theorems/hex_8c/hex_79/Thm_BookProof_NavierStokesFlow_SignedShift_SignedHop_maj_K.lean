-- Prove2me | Theorems.hex_8c.hex_79.Thm_BookProof_NavierStokesFlow_SignedShift_SignedHop_maj_K
-- name    : BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_K
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-09-10T09:19:14.438354+00:00
-- url     : https://prove2.me/theorems/8c795d39-2c8a-4c49-8a80-2d6e449738cc
-- title:
--   : S.maj.K = S.K
-- statement:
--   Lean 4 theorem `BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_K` (module `BookProof.NavierStokesFlow`), source chapter `BookProof/ChapterNavierStokesFlow.lean`.
-- source:
--   https://github.com/leonardopedrio/timepiece/blob/61595bc/BookProof/ChapterNavierStokesFlow.lean

-- Generated from ChapterNavierStokesSignedShift.lean — theorem BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_K
import Mathlib
import Definitions.hex_30.hex_72.Def_ChapterNavierStokesSignedShift
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.SignedShift
open BookProof.NavierStokesFlow.SignedShift.SignedHop









open scoped ENNReal




variable {ι : Type*}



variable {sym : ι → ℝ} (S : SignedHop ι sym)

theorem BookProof.NavierStokesFlow.SignedShift.SignedHop.maj_K : S.maj.K = S.K := by sorry
