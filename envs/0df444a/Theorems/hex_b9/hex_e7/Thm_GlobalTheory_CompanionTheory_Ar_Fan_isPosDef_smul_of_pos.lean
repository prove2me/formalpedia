-- Prove2me | Theorems.hex_b9.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Fan_isPosDef_smul_of_pos
-- name    : GlobalTheory.CompanionTheory.Ar.Fan.isPosDef_smul_of_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:28:52.993503+00:00
-- url     : https://prove2.me/theorems/b9e71166-4cde-5e53-acbe-3b96110a6840
-- title:
--   Fan: is Pos Def smul of pos
-- statement:
--   The Fan construction uses the is Pos Def smul of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ContactSetSpansOfPosDef.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/ConvexCones/ContactSetSpansOfPosDef.lean#L28-L34

import Mathlib
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_1e.hex_3c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_IsPosDefAddAndMemPsdCone
import Definitions.hex_61.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_MemRationalConeOfPerturbationStatement
import Definitions.hex_4f.hex_f4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsPsdFormsCoverContactSetStatement
import Definitions.hex_bf.hex_2c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ExistsBalancedFormsDominatingStatement
import Definitions.hex_27.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_ContactSetSpansOfPosDef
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
variable {X : Type} [AddCommGroup X]

theorem GlobalTheory.CompanionTheory.Ar.Fan.isPosDef_smul_of_pos {B : X →ₗ[ℤ] X →ₗ[ℤ] ℝ} (h : IsPosDef B) {t : ℝ} (ht : 0 < t) : IsPosDef (t • B) := by sorry
