-- Prove2me | Theorems.hex_6e.hex_0e.Thm_GlobalTheory_CompanionTheory_FarRegularityLevels_exists_lev
-- name    : GlobalTheory.CompanionTheory.FarRegularityLevels.exists_lev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:54:41.87345+00:00
-- url     : https://prove2.me/theorems/6e0e70f6-4ac3-5faf-bb28-2372bf32a50b
-- title:
--   Far Regularity Levels: exists lev
-- statement:
--   The Far Regularity Levels construction uses the exists lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FarRegOfLktUnitIneqFarNum.lean#L128-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FarRegOfLktUnitIneqFarNum.lean#L128-L168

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

theorem GlobalTheory.CompanionTheory.FarRegularityLevels.exists_lev (x : Fin n → ℝ) (hx : Antitone x) {L : ℝ} (hL : 0 ≤ L) :
    ∃ lev : Fin n → ℕ, Monotone lev ∧ (∀ a b, lev a < lev b → L ≤ x a - x b) ∧
      ∀ a b, lev a = lev b → |x a - x b| ≤ n * L := by sorry
