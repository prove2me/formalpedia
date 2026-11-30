-- Prove2me | Theorems.hex_b5.hex_d9.Thm_GlobalTheory_GaussMean_Density_integrable_gauss
-- name    : GlobalTheory.GaussMean.Density.integrable_gauss
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:30:20.239587+00:00
-- url     : https://prove2.me/theorems/b5d9ca86-5e41-4a86-b614-8f396bc1397c
-- title:
--   Density: integrable gauss
-- statement:
--   The Density construction uses the integrable gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianQuadricDensityExistsPosContinuous.lean#L130-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianQuadricDensityExistsPosContinuous.lean#L130-L137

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

theorem GlobalTheory.GaussMean.Density.integrable_gauss (n : ℕ) : Integrable (gauss : (Fin n → ℂ) → ℝ) := by sorry
