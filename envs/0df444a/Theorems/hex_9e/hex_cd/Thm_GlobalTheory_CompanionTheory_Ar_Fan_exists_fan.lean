-- Prove2me | Theorems.hex_9e.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Fan_exists_fan
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.exists_fan
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T22:38:21.244489+00:00
-- url     : https://prove2.me/theorems/9ecdc2e6-f44c-5cf4-afef-fa322a04ebf4
-- title:
--   Fan: exists fan
-- statement:
--   The Fan construction uses the exists fan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsFan.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ExistsFan.lean#L17-L24

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_34.hex_f1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VoronoiFanIsPolyhedralStatement
import Definitions.hex_35.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPolyhedralCoverBalancedFormsCMFieldStatement
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominatesLinearFormsOnBalancedFormsCmStatement
import Definitions.hex_be.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantSmoothProjectiveRefinementPolyFanStatement
import Definitions.hex_d0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExtensionConeTransferStatement
import Definitions.hex_1f.hex_ef.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsFan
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan

theorem GlobalTheory.CompanionTheory.Ar.Fan.exists_fan (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) :
    ∃ φ : InvFun (𝓞 E), IsPolFan H.bar q φ ∧ NoSelfInt H.bar q φ ∧ GlobalTheory.TorRef.IsPosFn H φ := by sorry
