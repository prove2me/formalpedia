-- Prove2me | Theorems.hex_cd.hex_cb.Thm_BookProof_FockCubicUnbounded_confNumber_confAt
-- name    : BookProof.FockCubicUnbounded.confNumber_confAt
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T11:33:12.960135+00:00
-- url     : https://prove2.me/theorems/cdcb1a7a-e841-425f-a240-54787b690610
-- title:
--   `BookProof.FockCubicUnbounded.confNumber_confAt` (k m : ℕ) : confNumber (confAt k m) = m
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockCubicUnbounded`.
--
--   `BookProof.FockCubicUnbounded.confNumber_confAt` (k m : ℕ) : confNumber (confAt k m) = m
--
--   Formalization note: Lean 4 identifier `BookProof.FockCubicUnbounded.confNumber_confAt`.

-- Generated from ChapterFockCubicUnbounded.lean — theorem BookProof.FockCubicUnbounded.confNumber_confAt
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Mathlib
import Definitions.hex_da.hex_a2.Def_ChapterFockCubicUnbounded
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.FockCubicUnbounded


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockFieldPerturbation

theorem BookProof.FockCubicUnbounded.confNumber_confAt (k m : ℕ) : confNumber (confAt k m) = m := by sorry
