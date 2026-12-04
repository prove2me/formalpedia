-- Prove2me | Theorems.hex_ad.hex_ba.Thm_GlobalTheory_CompanionTheory_UGeo_hs_nonneg
-- name    : GlobalTheory.CompanionTheory.UGeo.hs_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:24:29.746971+00:00
-- url     : https://prove2.me/theorems/adba03a1-8de0-53c1-81b8-07c570f1c40f
-- title:
--   UGeo: hs nonneg
-- statement:
--   The UGeo construction uses the hs nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HsConjTranspose.lean#L113-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HsConjTranspose.lean#L113-L113

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_d5.hex_95.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ParabolicSubgroupEquality
import Definitions.hex_a5.hex_79.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LineFacts
import Definitions.hex_e8.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HaarExistence
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Theorems.hex_f7.hex_a5.Thm_GlobalTheory_GaugeSubLip_hs_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UGeo
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
local notation "hs" => Formalism.REAL.hs

theorem GlobalTheory.CompanionTheory.UGeo.hs_nonneg (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ hs M := by sorry
