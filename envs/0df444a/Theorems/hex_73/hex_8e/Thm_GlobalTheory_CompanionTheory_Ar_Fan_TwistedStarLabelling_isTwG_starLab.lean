-- Prove2me | Theorems.hex_73.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_Fan_TwistedStarLabelling_isTwG_starLab
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.TwistedStarLabelling.isTwG_starLab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:43:21.990213+00:00
-- url     : https://prove2.me/theorems/738e1705-c81b-5913-94cb-4a0f9ab776fb
-- title:
--   Twisted Star Labelling: is Tw G star Lab
-- statement:
--   The Twisted Star Labelling construction uses the is Tw G star Lab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsTwistedSimplicialStarLabel.lean#L14-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsTwistedSimplicialStarLabel.lean#L14-L46

import Mathlib
import Definitions.hex_23.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionInvariantLabelling
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_03.hex_ad.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CellFaceRestrictionStatement
import Definitions.hex_13.hex_fb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsTwistedSimplicialStarLabel
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.StarLab GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.TwistedStarLabelling

theorem GlobalTheory.CompanionTheory.Ar.Fan.TwistedStarLabelling.isTwG_starLab {O : Type} [CommRing O] (w0 : O) {lab w : InvFun O}
    (hl : IsTwG w0 lab) (hw : IsTwG w0 w) : IsTwG w0 (starLab lab w) := by sorry
