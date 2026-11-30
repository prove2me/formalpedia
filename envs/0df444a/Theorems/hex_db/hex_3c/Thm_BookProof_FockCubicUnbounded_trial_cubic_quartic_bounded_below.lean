-- Prove2me | Theorems.hex_db.hex_3c.Thm_BookProof_FockCubicUnbounded_trial_cubic_quartic_bounded_below
-- name    : BookProof.FockCubicUnbounded.trial_cubic_quartic_bounded_below
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T11:35:43.035149+00:00
-- url     : https://prove2.me/theorems/db3c3243-0cc0-48e9-bad6-07cc0b5c3108
-- title:
--   `BookProof.FockCubicUnbounded.trial_cubic_quartic_bounded_below` (k n : ℕ) (hn : 1 ≤ n) (lam c : ℝ) : -(lam ^ 4 / 4 + 2 * lam ^ 2) * ‖toLp (trial k n c)‖ ^ 2 ≤ numberQuad (trial k
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockCubicUnbounded`.
--
--   `BookProof.FockCubicUnbounded.trial_cubic_quartic_bounded_below` (k n : ℕ) (hn : 1 ≤ n) (lam c : ℝ) : -(lam ^ 4 / 4 + 2 * lam ^ 2) * ‖toLp (trial k n c)‖ ^ 2 ≤ numberQuad (trial k n c) + lam * (inner ℂ (toLp (trial k n c)) (toLp (cubeA k (trial k n c))) : ℂ).re + (inner ℂ (toLp (trial k n c)) (toLp (quartA k (trial k n c))) : ℂ).re
--
--   Formalization note: Lean 4 identifier `BookProof.FockCubicUnbounded.trial_cubic_quartic_bounded_below`.

-- Generated from ChapterFockCubicUnbounded.lean — theorem BookProof.FockCubicUnbounded.trial_cubic_quartic_bounded_below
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

theorem BookProof.FockCubicUnbounded.trial_cubic_quartic_bounded_below (k n : ℕ) (hn : 1 ≤ n) (lam c : ℝ) :
    -(lam ^ 4 / 4 + 2 * lam ^ 2) * ‖toLp (trial k n c)‖ ^ 2
      ≤ numberQuad (trial k n c)
        + lam * (inner ℂ (toLp (trial k n c)) (toLp (cubeA k (trial k n c))) : ℂ).re
        + (inner ℂ (toLp (trial k n c)) (toLp (quartA k (trial k n c))) : ℂ).re := by sorry
