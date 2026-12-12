-- Prove2me | Theorems.hex_83.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_Fan_isMin2_sum_smul
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.isMin2_sum_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:29:12.317029+00:00
-- url     : https://prove2.me/theorems/83e6f338-4b8d-5f13-932c-7ad2e0a5d3f9
-- title:
--   Fan: is Min2 sum smul
-- statement:
--   The Fan construction uses the is Min2 sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/MemConeOfModTwoLift.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/MemConeOfModTwoLift.lean#L15-L19

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_d8.hex_57.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_VorFunValueLe
import Definitions.hex_e5.hex_c1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsNatCombOfToRealMemRcone
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_9e.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_MemConeOfModTwoLift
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

theorem GlobalTheory.CompanionTheory.Ar.Fan.isMin2_sum_smul {X : Type} [AddCommGroup X] {m : ℕ} (B : Fin m → X →ₗ[ℤ] X →ₗ[ℤ] ℝ) (c : Fin m → ℝ) (y : X)
    (hc : ∀ i, 0 ≤ c i) (hB : ∀ i, IsMin2 (B i) y) : IsMin2 (∑ i, c i • B i) y := by sorry
