-- Prove2me | Theorems.hex_4e.hex_02.Thm_GlobalTheory_GaussMean_Sphere_ball_integral
-- name    : GlobalTheory.GaussMean.Sphere.ball_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:47:36.72692+00:00
-- url     : https://prove2.me/theorems/4e02ceb8-6649-588c-a856-66fb4fbb6ef2
-- title:
--   Sphere: ball integral
-- statement:
--   The Sphere construction uses the ball integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussDensSphere.lean#L56-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussDensSphere.lean#L56-L90

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussDensSphere
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Sphere

theorem GlobalTheory.GaussMean.Sphere.ball_integral (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ y in {y : Fin (n + 1) → ℂ | qEps (allPos (n + 1)) y ≤ t}, gauss y =
      2 * Real.pi ^ (n + 1) / (n.factorial : ℝ) *
        ∫ r in (0 : ℝ)..Real.sqrt t, r ^ (2 * n + 1) * Real.exp (-r ^ 2) := by sorry
