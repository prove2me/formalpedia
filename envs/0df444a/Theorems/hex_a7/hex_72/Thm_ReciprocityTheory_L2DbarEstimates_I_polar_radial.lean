-- Prove2me | Theorems.hex_a7.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_I_polar_radial
-- name    : ReciprocityTheory.L2DbarEstimates.I.polar_radial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T10:58:13.455271+00:00
-- url     : https://prove2.me/theorems/a7727de2-f7b9-4dc8-80c2-935dfee76248
-- title:
--   I: polar radial
-- statement:
--   The I construction uses the polar radial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/PolarBallReal.lean#L28-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/PolarBallReal.lean#L28-L65

import Definitions.hex_e4.hex_bb.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_BergmanExistsStatement
import Definitions.hex_8e.hex_00.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_PolarBallReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Module Set
open scoped ENNReal ContDiff

theorem ReciprocityTheory.L2DbarEstimates.I.polar_radial (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in Ioi (0:ℝ), y ^ (2 * n - 1) •
        (Icc (Real.sqrt a) (Real.sqrt b)).indicator (fun t : ℝ => (t ^ 2) ^ (-(n : ℝ))) y =
      Real.log (b / a) / 2 := by sorry
