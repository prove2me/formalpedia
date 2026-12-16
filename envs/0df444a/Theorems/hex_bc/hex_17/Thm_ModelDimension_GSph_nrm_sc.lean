-- Prove2me | Theorems.hex_bc.hex_17.Thm_ModelDimension_GSph_nrm_sc
-- name    : ModelDimension.GSph.nrm_sc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:41:53.439351+00:00
-- url     : https://prove2.me/theorems/bc1750a0-a879-5c46-99c3-fbc6e0c460b3
-- title:
--   GSph: nrm sc
-- statement:
--   The GSph construction uses the nrm sc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GaussianSphereMeanIntegral.lean#L92-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/GaussianSphereMeanIntegral.lean#L92-L102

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

theorem ModelDimension.GSph.nrm_sc (h : HermNorm n) {c : Fin e → ℝ} (hc : ∀ i, 0 < c i) (u : Fin e × Fin n → ℂ) :
    nrmGroups h e (sc c u) = nrmGroups h e u := by sorry
