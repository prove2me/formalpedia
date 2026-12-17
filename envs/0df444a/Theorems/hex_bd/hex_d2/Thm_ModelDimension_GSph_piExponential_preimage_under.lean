-- Prove2me | Theorems.hex_bd.hex_d2.Thm_ModelDimension_GSph_piExponential_preimage_under
-- name    : ModelDimension.GSph.piExponential_preimage_under
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:57:41.687076+00:00
-- url     : https://prove2.me/theorems/bdd2b472-eac4-5780-96bd-93068839cd8b
-- title:
--   GSph: pi Exponential preimage under
-- statement:
--   The GSph construction uses the pi Exponential preimage under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GaussianSphereMeanIntegral.lean#L218-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GaussianSphereMeanIntegral.lean#L218-L225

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

theorem ModelDimension.GSph.piExponential_preimage_under (h : HermNorm n) (u : Fin e × Fin n → ℂ) :
    exP e ((fun s => (s, u)) ⁻¹' under h e) = rowGauss h u := by sorry
