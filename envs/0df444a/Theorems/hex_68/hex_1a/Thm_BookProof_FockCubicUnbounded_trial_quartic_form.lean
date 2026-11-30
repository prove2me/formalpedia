-- Prove2me | Theorems.hex_68.hex_1a.Thm_BookProof_FockCubicUnbounded_trial_quartic_form
-- name    : BookProof.FockCubicUnbounded.trial_quartic_form
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T11:35:36.143334+00:00
-- url     : https://prove2.me/theorems/681ae69b-e4b7-4cba-b679-878f91fe9391
-- title:
--   `BookProof.FockCubicUnbounded.trial_quartic_form` (k n : ℕ) (c : ℝ) : (inner ℂ (toLp (trial k n c)) (toLp (quartA k (trial k n c))) : ℂ).re = (n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) + 3
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockCubicUnbounded`.
--
--   `BookProof.FockCubicUnbounded.trial_quartic_form` (k n : ℕ) (c : ℝ) : (inner ℂ (toLp (trial k n c)) (toLp (quartA k (trial k n c))) : ℂ).re = (n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) + 3) * ((n : ℝ) + 2) * c ^ 2
--
--   Formalization note: Lean 4 identifier `BookProof.FockCubicUnbounded.trial_quartic_form`.

-- Generated from ChapterFockCubicUnbounded.lean — theorem BookProof.FockCubicUnbounded.trial_quartic_form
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

theorem BookProof.FockCubicUnbounded.trial_quartic_form (k n : ℕ) (c : ℝ) :
    (inner ℂ (toLp (trial k n c)) (toLp (quartA k (trial k n c))) : ℂ).re
      = (n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) + 3) * ((n : ℝ) + 2) * c ^ 2 := by sorry
