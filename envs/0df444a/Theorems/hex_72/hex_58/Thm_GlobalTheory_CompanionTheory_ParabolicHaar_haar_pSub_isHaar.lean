-- Prove2me | Theorems.hex_72.hex_58.Thm_GlobalTheory_CompanionTheory_ParabolicHaar_haar_pSub_isHaar
-- name    : GlobalTheory.CompanionTheory.ParabolicHaar.haar_pSub_isHaar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:58:16.111912+00:00
-- url     : https://prove2.me/theorems/72585739-7a1f-529b-9f8e-e021766c775b
-- title:
--   Parabolic Haar: haar p Sub is Haar
-- statement:
--   The Parabolic Haar construction uses the haar p Sub is Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HaarExistence.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HaarExistence.lean#L57-L59

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_e8.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParabolicHaar
open CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ParabolicHaar.haar_pSub_isHaar (ε : Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℂ) :
    (Measure.haar : Measure (PSub ε A)).IsHaarMeasure := by sorry
