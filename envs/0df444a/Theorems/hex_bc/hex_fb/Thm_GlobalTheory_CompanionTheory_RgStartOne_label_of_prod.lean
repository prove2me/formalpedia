-- Prove2me | Theorems.hex_bc.hex_fb.Thm_GlobalTheory_CompanionTheory_RgStartOne_label_of_prod
-- name    : GlobalTheory.CompanionTheory.RgStartOne.label_of_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:14:40.959049+00:00
-- url     : https://prove2.me/theorems/bcfba678-e0e0-5520-88cd-a42c0beb60a7
-- title:
--   Rg Start One: label of prod
-- statement:
--   The Rg Start One construction uses the label of prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetInitial.lean#L448-L501
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetInitial.lean#L448-L501

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_13.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PolynomialNilpotentPath
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_ab.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsEvalAtOfMem
import Definitions.hex_44.hex_7b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetInitial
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgStartOne
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL GlobalTheory.CompanionTheory.RgTransport
open Polynomial

theorem GlobalTheory.CompanionTheory.RgStartOne.label_of_prod {ι : Type} [DecidableEq ι] (χ : ι → ℂ) (T : Finset ι) :
    ∀ g : Fin 3 → ℂ[X], (∀ i, (g i).Monic) → ∏ i, g i = ∏ s ∈ T, (X + C (χ s)) →
      ∃ L : ι → Fin 3, ∀ i, g i = ∏ s ∈ T.filter (fun s => L s = i), (X + C (χ s)) := by sorry
