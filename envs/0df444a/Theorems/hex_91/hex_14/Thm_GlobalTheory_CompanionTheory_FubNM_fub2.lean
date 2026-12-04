-- Prove2me | Theorems.hex_91.hex_14.Thm_GlobalTheory_CompanionTheory_FubNM_fub2
-- name    : GlobalTheory.CompanionTheory.FubNM.fub2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:11:12.798354+00:00
-- url     : https://prove2.me/theorems/9114803f-3750-50fa-839b-9a8a1978a947
-- title:
--   Fub NM: fub2
-- statement:
--   The Fub NM construction uses the fub2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FubiniParabolicMultiple.lean#L85-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FubiniParabolicMultiple.lean#L85-L187

import Mathlib
import Definitions.hex_2c.hex_76.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_Fub2
import Definitions.hex_d5.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ParabolicSubgroupEquality
import Definitions.hex_76.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FlagFacts
import Definitions.hex_e8.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistence
import Definitions.hex_a4.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicMeasureModulus
import Definitions.hex_33.hex_1b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FubiniParabolicMultiple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FubNM
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S ReciprocityTheory.ChartRestriction.DS GlobalTheory.FlagMeas Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.CompanionTheory.FubNM.fub2 : Fub2 := by sorry
