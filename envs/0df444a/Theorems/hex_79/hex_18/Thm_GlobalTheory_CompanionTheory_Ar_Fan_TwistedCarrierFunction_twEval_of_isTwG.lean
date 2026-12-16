-- Prove2me | Theorems.hex_79.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_Fan_TwistedCarrierFunction_twEval_of_isTwG
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.TwistedCarrierFunction.twEval_of_isTwG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:37:24.908245+00:00
-- url     : https://prove2.me/theorems/79188fc8-ff37-5c5f-885d-e20b695f4a21
-- title:
--   Twisted Carrier Function: tw Eval of is Tw G
-- statement:
--   The Twisted Carrier Function construction uses the tw Eval of is Tw G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CarrierFunctionTwistedGalois.lean#L13-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/CarrierFunctionTwistedGalois.lean#L13-L37

import Mathlib
import Definitions.hex_16.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimInvFunHostFixingAutInvariant
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_7b.hex_82.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CarrierFunctionTwistedGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.TwistedCarrierFunction

theorem GlobalTheory.CompanionTheory.Ar.Fan.TwistedCarrierFunction.twEval_of_isTwG {O : Type} [CommRing O] {w0 : O} {ψ : InvFun O}
    (htw : IsTwG w0 ψ) {σ : O ≃+* O} (hσ : σ w0 = w0) : Tw.TwEval σ ψ := by sorry
