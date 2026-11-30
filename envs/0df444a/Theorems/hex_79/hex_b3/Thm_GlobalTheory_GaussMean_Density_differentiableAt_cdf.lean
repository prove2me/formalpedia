-- Prove2me | Theorems.hex_79.hex_b3.Thm_GlobalTheory_GaussMean_Density_differentiableAt_cdf
-- name    : GlobalTheory.GaussMean.Density.differentiableAt_cdf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:29:15.518611+00:00
-- url     : https://prove2.me/theorems/79b37a93-d7d8-433b-89d8-06ad3c89d6ba
-- title:
--   Density: differentiable At cdf
-- statement:
--   The Density construction uses the differentiable At cdf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianQuadricDensityExistsPosContinuous.lean#L191-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianQuadricDensityExistsPosContinuous.lean#L191-L193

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

theorem GlobalTheory.GaussMean.Density.differentiableAt_cdf : ∀ {n : ℕ} (ε : Fin n → Bool) {t : ℝ}, t ≠ 0 → DifferentiableAt ℝ (cdf ε) t
  := by sorry
