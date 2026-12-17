-- Prove2me | Theorems.hex_a3.hex_e1.Thm_ModelDimension_GSph_rowN_coefRows
-- name    : ModelDimension.GSph.rowN_coefRows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:58:14.803051+00:00
-- url     : https://prove2.me/theorems/a3e15c73-910a-5aec-8276-8ed7f30edc44
-- title:
--   GSph: row N coef Rows
-- statement:
--   The GSph construction uses the row N coef Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GaussianSphereMeanIntegral.lean#L341-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GaussianSphereMeanIntegral.lean#L341-L348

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

theorem ModelDimension.GSph.rowN_coefRows (h : HermNorm n) (π : Fin (e + 1) → Fin n → ℂ) (i : Fin e) :
    rowN h (coefRows h π) i ^ 2 = ∑ j, ‖π i.succ j‖ ^ 2 := by sorry
