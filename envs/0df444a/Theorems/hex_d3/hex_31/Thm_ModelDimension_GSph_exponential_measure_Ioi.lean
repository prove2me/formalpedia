-- Prove2me | Theorems.hex_d3.hex_31.Thm_ModelDimension_GSph_exponential_measure_Ioi
-- name    : ModelDimension.GSph.exponential_measure_Ioi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:58:12.959867+00:00
-- url     : https://prove2.me/theorems/d3310874-6ad0-5133-862c-19ea60b2313b
-- title:
--   GSph: exponential measure Ioi
-- statement:
--   The GSph construction uses the exponential measure Ioi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GaussianSphereMeanIntegral.lean#L172-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GaussianSphereMeanIntegral.lean#L172-L176

import Mathlib
import Definitions.hex_f6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFinite
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_9c.hex_50.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_GaussianSphereMeanIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open ModelDimension ModelDimension.GSph
noncomputable section
variable {n e : ℕ}

theorem ModelDimension.GSph.exponential_measure_Ioi {t : ℝ} (ht : 0 ≤ t) : ex1 (Set.Ioi t) = ENNReal.ofReal (Real.exp (-t)) := by sorry
