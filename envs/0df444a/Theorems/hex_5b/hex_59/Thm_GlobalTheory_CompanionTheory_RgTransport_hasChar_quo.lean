-- Prove2me | Theorems.hex_5b.hex_59.Thm_GlobalTheory_CompanionTheory_RgTransport_hasChar_quo
-- name    : GlobalTheory.CompanionTheory.RgTransport.hasChar_quo
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:12:20.226677+00:00
-- url     : https://prove2.me/theorems/5b592802-23b9-5168-936d-524006d75707
-- title:
--   Rg Transport: has Char quo
-- statement:
--   The Rg Transport construction uses the has Char quo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HasCharSub.lean#L123-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HasCharSub.lean#L123-L132

import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_6e.hex_ea.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmRowForm
import Definitions.hex_dc.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ConjQdet
import Definitions.hex_f8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CapelliLowestGelfandConj
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteIdem
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgTransport
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgTransport.hasChar_quo (Y : GMod n) (S : Submodule ℂ Y.V) (h : ∀ a b, ∀ x ∈ S, Y.E a b x ∈ S) {χ : Fin n → ℂ}
    (hY : HasChar Y χ) : HasChar (quoMod Y S h) χ := by sorry
