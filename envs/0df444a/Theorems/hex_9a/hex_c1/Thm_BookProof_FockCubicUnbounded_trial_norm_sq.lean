-- Prove2me | Theorems.hex_9a.hex_c1.Thm_BookProof_FockCubicUnbounded_trial_norm_sq
-- name    : BookProof.FockCubicUnbounded.trial_norm_sq
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T11:34:51.760605+00:00
-- url     : https://prove2.me/theorems/9ac16dc3-0719-4da6-975e-2ec76c7c2a0e
-- title:
--   `BookProof.FockCubicUnbounded.trial_norm_sq` (k n : ℕ) (c : ℝ) : ‖toLp (trial k n c)‖ ^ 2 = 1 + c ^ 2
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockCubicUnbounded`.
--
--   `BookProof.FockCubicUnbounded.trial_norm_sq` (k n : ℕ) (c : ℝ) : ‖toLp (trial k n c)‖ ^ 2 = 1 + c ^ 2
--
--   Formalization note: Lean 4 identifier `BookProof.FockCubicUnbounded.trial_norm_sq`.

-- Generated from ChapterFockCubicUnbounded.lean — theorem BookProof.FockCubicUnbounded.trial_norm_sq
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Mathlib
import Definitions.hex_da.hex_a2.Def_ChapterFockCubicUnbounded
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_ef.hex_6a.Def_ChapterTempleSeparationNecessary
open BookProof.FockSecondQuantization
open BookProof.TempleSeparationNecessary
open BookProof.FockCubicUnbounded


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockFieldPerturbation

theorem BookProof.FockCubicUnbounded.trial_norm_sq (k n : ℕ) (c : ℝ) : ‖toLp (trial k n c)‖ ^ 2 = 1 + c ^ 2 := by sorry
