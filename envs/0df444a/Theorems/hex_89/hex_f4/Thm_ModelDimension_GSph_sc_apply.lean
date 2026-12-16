-- Prove2me | Theorems.hex_89.hex_f4.Thm_ModelDimension_GSph_sc_apply
-- name    : ModelDimension.GSph.sc_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:41:28.96847+00:00
-- url     : https://prove2.me/theorems/89f4d5ad-e1c3-5e49-90cf-5974e6b1fd1d
-- title:
--   GSph: sc apply
-- statement:
--   The GSph construction uses the sc apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GaussianSphereMeanIntegral.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GaussianSphereMeanIntegral.lean#L62-L63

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

theorem ModelDimension.GSph.sc_apply (c : Fin e → ℝ) (u : Fin e × Fin n → ℂ) (ij : Fin e × Fin n) :
    sc c u ij = (c ij.1 : ℂ) * u ij := by sorry
