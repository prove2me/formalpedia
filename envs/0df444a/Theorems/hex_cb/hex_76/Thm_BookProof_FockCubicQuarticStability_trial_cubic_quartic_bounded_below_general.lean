-- Prove2me | Theorems.hex_cb.hex_76.Thm_BookProof_FockCubicQuarticStability_trial_cubic_quartic_bounded_below_general
-- name    : BookProof.FockCubicQuarticStability.trial_cubic_quartic_bounded_below_general
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-21T11:47:32.89729+00:00
-- url     : https://prove2.me/theorems/cb7682ff-1d62-4f85-a326-546716282ee8
-- title:
--   `BookProof.FockCubicQuarticStability.trial_cubic_quartic_bounded_below_general` (k : ℕ) (lam : ℝ) (u : FockAlg) : -(2 * lam ^ 4 + lam ^ 2 + 1 / 8) * ‖toLp u‖ ^ 2 ≤ numberQuad u + l
-- statement:
--   Prove the following Lean 4 theorem from `ChapterFockCubicQuarticStability`.
--
--   `BookProof.FockCubicQuarticStability.trial_cubic_quartic_bounded_below_general` (k : ℕ) (lam : ℝ) (u : FockAlg) : -(2 * lam ^ 4 + lam ^ 2 + 1 / 8) * ‖toLp u‖ ^ 2 ≤ numberQuad u + lam * (inner ℂ (toLp u) (toLp (cubeA k u)) : ℂ).re + (inner ℂ (toLp u) (toLp (quartA k u)) : ℂ).re
--
--   Formalization note: Lean 4 identifier `BookProof.FockCubicQuarticStability.trial_cubic_quartic_bounded_below_general`.

-- Generated from ChapterFockCubicQuarticStability.lean — theorem BookProof.FockCubicQuarticStability.trial_cubic_quartic_bounded_below_general
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Definitions.hex_da.hex_a2.Def_ChapterFockCubicUnbounded
import Mathlib
import Definitions.hex_bd.hex_aa.Def_ChapterFockCubicQuarticStability
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockSecondQuantization
open BookProof.FockCubicQuarticStability


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockFieldPerturbation
open BookProof.FockCubicUnbounded

theorem BookProof.FockCubicQuarticStability.trial_cubic_quartic_bounded_below_general (k : ℕ) (lam : ℝ) (u : FockAlg) :
    -(2 * lam ^ 4 + lam ^ 2 + 1 / 8) * ‖toLp u‖ ^ 2
      ≤ numberQuad u
        + lam * (inner ℂ (toLp u) (toLp (cubeA k u)) : ℂ).re
        + (inner ℂ (toLp u) (toLp (quartA k u)) : ℂ).re := by sorry
