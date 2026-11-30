-- Prove2me | Theorems.hex_58.hex_f8.Thm_GlobalTheory_GaussMean_Density_hasDerivAt_expAvg_one
-- name    : GlobalTheory.GaussMean.Density.hasDerivAt_expAvg_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:46:21.618522+00:00
-- url     : https://prove2.me/theorems/58f8cf27-805a-5c1e-8bbb-275887194382
-- title:
--   Density: has Deriv At exp Avg one
-- statement:
--   The Density construction uses the has Deriv At exp Avg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianQuadricDensityExistsPosContinuous.lean#L25-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianQuadricDensityExistsPosContinuous.lean#L25-L57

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

theorem GlobalTheory.GaussMean.Density.hasDerivAt_expAvg_one {G : ℝ → ℝ} (hm : Measurable G) {C : ℝ} (hb : ∀ u, |G u| ≤ C) {t : ℝ}
    (hc : ContinuousAt G t) : HasDerivAt (expAvg G 1) (G t - expAvg G 1 t) t := by sorry
