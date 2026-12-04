-- Prove2me | Theorems.hex_5b.hex_e5.Thm_GlobalTheory_CompanionTheory_GradLine_J_pM_J
-- name    : GlobalTheory.CompanionTheory.GradLine.J_pM_J
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:54:19.077685+00:00
-- url     : https://prove2.me/theorems/5be5d3dd-9c45-5eee-a4e8-1ce4c54d4912
-- title:
--   Grad Line: J p M J
-- statement:
--   The Grad Line construction uses the J p M J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LineFacts.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LineFacts.lean#L58-L59

import Mathlib
import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableFlagLocalSizesUnitary
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_76.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FlagFacts
import Definitions.hex_a5.hex_79.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Finset
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GradLine
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S GlobalTheory.FlagMeas Formalism.MainNotions.S GlobalTheory.CompanionTheory.GradFlag
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.CompanionTheory.GradLine.J_pM_J (hG : IsGrad ε A) : Formalism.REAL.Jm ε * pM A * Formalism.REAL.Jm ε = qM A := by sorry
