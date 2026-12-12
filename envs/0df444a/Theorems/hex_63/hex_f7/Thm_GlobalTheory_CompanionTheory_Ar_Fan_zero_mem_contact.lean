-- Prove2me | Theorems.hex_63.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Fan_zero_mem_contact
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.zero_mem_contact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:27:20.470994+00:00
-- url     : https://prove2.me/theorems/63f7f7e0-b5c8-59e3-b9c4-578f5776539e
-- title:
--   Fan: zero mem contact
-- statement:
--   The Fan construction uses the zero mem contact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/CountingDefinitions/VoronoiMeans/VorFunEvalEqFineMean.lean#L184-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/CountingDefinitions/VoronoiMeans/VorFunEvalEqFineMean.lean#L184-L185

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictIff
import Definitions.hex_e9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinRepsProjectiveFinrankLeNumberField
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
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
variable {X : Type} [AddCommGroup X]

theorem GlobalTheory.CompanionTheory.Ar.Fan.zero_mem_contact {O : Type} [CommRing O] (bar : O → O) [Module O X] {ι : Type} (a : ι → X) :
    (0 : X →ₗ[ℤ] X →ₗ[ℤ] ℝ) ∈ contact bar a := by sorry
