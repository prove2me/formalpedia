-- Prove2me | Theorems.hex_70.hex_53.Thm_BookProof_FockCubicUnbounded_up_confAt
-- name    : BookProof.FockCubicUnbounded.up_confAt
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T11:33:25.705991+00:00
-- url     : https://prove2.me/theorems/7053464a-0574-469c-bd46-47bbdc9710a9
-- title:
--   `BookProof.FockCubicUnbounded.up_confAt` (k m : ℕ) : up k (confAt k m) = confAt k (m + 1)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockCubicUnbounded`.
--
--   `BookProof.FockCubicUnbounded.up_confAt` (k m : ℕ) : up k (confAt k m) = confAt k (m + 1)
--
--   Formalization note: Lean 4 identifier `BookProof.FockCubicUnbounded.up_confAt`.

-- Generated from ChapterFockCubicUnbounded.lean — theorem BookProof.FockCubicUnbounded.up_confAt
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Mathlib
import Definitions.hex_da.hex_a2.Def_ChapterFockCubicUnbounded
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockSecondQuantization
open BookProof.FockCubicUnbounded


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockFieldPerturbation

theorem BookProof.FockCubicUnbounded.up_confAt (k m : ℕ) : up k (confAt k m) = confAt k (m + 1) := by sorry
