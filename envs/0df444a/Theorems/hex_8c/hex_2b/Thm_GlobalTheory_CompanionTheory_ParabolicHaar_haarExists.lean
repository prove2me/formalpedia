-- Prove2me | Theorems.hex_8c.hex_2b.Thm_GlobalTheory_CompanionTheory_ParabolicHaar_haarExists
-- name    : GlobalTheory.CompanionTheory.ParabolicHaar.haarExists
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:59:15.268965+00:00
-- url     : https://prove2.me/theorems/8c2bd6f9-6c1a-5ef6-a512-15fec7afd395
-- title:
--   Parabolic Haar: haar Exists
-- statement:
--   The Parabolic Haar construction uses the haar Exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HaarExistence.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HaarExistence.lean#L61-L63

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

theorem GlobalTheory.CompanionTheory.ParabolicHaar.haarExists : CompanionTheory.RgExh.Dec.L.HaarExists := by sorry
