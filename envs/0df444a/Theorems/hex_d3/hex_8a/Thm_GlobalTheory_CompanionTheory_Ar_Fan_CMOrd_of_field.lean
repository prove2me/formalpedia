-- Prove2me | Theorems.hex_d3.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Fan_CMOrd_of_field
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.CMOrd.of_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:15:15.073416+00:00
-- url     : https://prove2.me/theorems/d38a4652-5a35-5070-ad1f-9c0a5ea31c7c
-- title:
--   CMOrd: of field
-- statement:
--   The CMOrd construction uses the of field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/CountingDefinitions/VoronoiMeans/VorFunEvalEqFineMean.lean#L104-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/CountingDefinitions/VoronoiMeans/VorFunEvalEqFineMean.lean#L104-L110

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictIff
import Definitions.hex_e9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinRepsProjectiveFinrankLeNumberField
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory.CompanionTheory.Ar.Fan.CMOrd
variable {O : Type} [CommRing O] {bar : O → O}

theorem GlobalTheory.CompanionTheory.Ar.Fan.CMOrd.of_field {E : Type} [Field E] [NumberField E] {b : 𝓞 E → 𝓞 E}
    (hb : ∀ (φ : E →+* ℂ) (a : 𝓞 E), φ (b a : E) = starRingEnd ℂ (φ (a : E))) : CMOrd (𝓞 E) b := by sorry
