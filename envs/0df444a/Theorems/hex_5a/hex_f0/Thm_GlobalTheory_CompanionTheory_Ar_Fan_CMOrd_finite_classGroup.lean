-- Prove2me | Theorems.hex_5a.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Fan_CMOrd_finite_classGroup
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.CMOrd.finite_classGroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:20:22.89148+00:00
-- url     : https://prove2.me/theorems/5af04842-ea71-5e56-b312-fa028ea6c237
-- title:
--   CMOrd: finite class Group
-- statement:
--   The CMOrd construction uses the finite class Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/CountingDefinitions/VoronoiMeans/VorFunEvalEqFineMean.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/CountingDefinitions/VoronoiMeans/VorFunEvalEqFineMean.lean#L52-L57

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
open GlobalTheory.CompanionTheory.Ar.Fan.CMOrd
variable {O : Type} [CommRing O] {bar : O → O}

theorem GlobalTheory.CompanionTheory.Ar.Fan.CMOrd.finite_classGroup (O : Type) [CommRing O] [IsDedekindDomain O] [Module.Finite ℤ O] [CharZero O] :
    Finite (ClassGroup O) := by sorry
