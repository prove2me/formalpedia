-- Prove2me | Theorems.hex_a4.hex_f0.Thm_GlobalTheory_GaussMean_Density_hasDerivAt_expAvg
-- name    : GlobalTheory.GaussMean.Density.hasDerivAt_expAvg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:45:33.291972+00:00
-- url     : https://prove2.me/theorems/a4f07cda-f80a-4882-bf1c-a8aa6f5cb71e
-- title:
--   Density: has Deriv At exp Avg
-- statement:
--   The Density construction uses the has Deriv At exp Avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianQuadricDensityExistsPosContinuous.lean#L59-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianQuadricDensityExistsPosContinuous.lean#L59-L75

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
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
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Density

theorem GlobalTheory.GaussMean.Density.hasDerivAt_expAvg {G : ℝ → ℝ} (hm : Measurable G) {C : ℝ} (hb : ∀ u, |G u| ≤ C) (s : Bool) {t : ℝ}
    (hc : ContinuousAt G t) :
    HasDerivAt (expAvg G (sgn ℝ s)) (sgn ℝ s * (G t - expAvg G (sgn ℝ s) t)) t := by sorry
