-- Prove2me | Theorems.hex_af.hex_ad.Thm_GlobalTheory_CompanionTheory_FarRegularityLevels_rho_sum
-- name    : GlobalTheory.CompanionTheory.FarRegularityLevels.rho_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:54:42.200288+00:00
-- url     : https://prove2.me/theorems/afadd729-9c36-5cb8-8b40-4316cd03e1a7
-- title:
--   Far Regularity Levels: rho sum
-- statement:
--   The Far Regularity Levels construction uses the rho sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FarRegOfLktUnitIneqFarNum.lean#L16-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FarRegOfLktUnitIneqFarNum.lean#L16-L40

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_b1.hex_5b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FarRegOfLktUnitIneqFarNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FarRegularityLevels
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open PI.UpqRep (rhoC rhoN lowK nsq vNormSq)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.FarRegularityLevels.rho_sum (ε : Fin n → Bool) (a : Fin n) :
    rhoN ε a + rhoC ε a = ((n : ℝ) - 1) / 2 - ((a : ℕ) : ℝ) := by sorry
