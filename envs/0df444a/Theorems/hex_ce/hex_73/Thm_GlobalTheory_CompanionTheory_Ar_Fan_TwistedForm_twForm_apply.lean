-- Prove2me | Theorems.hex_ce.hex_73.Thm_GlobalTheory_CompanionTheory_Ar_Fan_TwistedForm_twForm_apply
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.TwistedForm.twForm_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:21:16.159919+00:00
-- url     : https://prove2.me/theorems/ce7391e9-0468-5300-bc41-178019aa79b2
-- title:
--   Twisted Form: tw Form apply
-- statement:
--   The Twisted Form construction uses the tw Form apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/MarkingValueGaloisInvariant.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/MarkingValueGaloisInvariant.lean#L29-L30

import Mathlib
import Definitions.hex_14.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkedFormIndicatorValueInvariantHostFixingAut
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_38.hex_e7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_MarkingValueGaloisInvariant
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.TwistedForm
variable {O : Type} [CommRing O]

theorem GlobalTheory.CompanionTheory.Ar.Fan.TwistedForm.twForm_apply (σ : O ≃+* O) (n : ℕ) (β : LinearMap.BilinForm ℤ (Fin n → O)) (a b : Fin n → O) :
    twForm σ n β a b = β (fun j => σ (a j)) (fun j => σ (b j)) := by sorry

attribute [defeq] GlobalTheory.CompanionTheory.Ar.Fan.TwistedForm.twForm_apply
